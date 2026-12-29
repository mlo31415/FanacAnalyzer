from typing import Callable, Set
from time import localtime, strftime

import os
import sys
import re
import math
import html
import datetime
import csv
import queue
import threading
import jsonpickle
import urllib.parse
import tkinter as tk
from tkinter import scrolledtext
from collections import defaultdict, Counter
from difflib import SequenceMatcher

import FanacOrgReaders
from SharedReaders import FetchFileFromServer, InputFilePathname

from Settings import Settings
from FanzineIssueSpecPackage import FanzineIssueInfo, FanzineCounts, FanzineDate, FanzineSerial
from Log import Log, LogOpen, LogClose, LogFailureAndRaiseIfMissing, LogError
from HelpersPackage import ReadList, FormatLink, RemoveArticles, UnicodeToHtml2
from HelpersPackage import RemoveAllHTMLTags2, FlattenPersonsNameForSorting, FlattenTextForSorting
from HelpersPackage import UnscrambleListOfNames, Pluralize
from FanacFanzinesHelpers import ReadClassicFanzinesTable
from MailingsReport import GenerateMailingsReports


def main():
    LogOpen("Log - FanacAnalyzer - Detailed Analysis Log.txt", "Log - FanacAnalyzer - Error Log.txt")
    Log("Started")

    Settings().Load("FanacAnalyzer Parameters.txt", MustExist=True)

    # Read the command line argument, if any, which will override rootDir
    rootDir="."
    if len(sys.argv) > 1:
        rootDir=sys.argv[1]
    rootDir=Settings().Get("root directory", rootDir)   # So will a value in the parameters file

    # Make sure the root directory exists
    if not os.path.isdir(rootDir):
        os.mkdir(rootDir)
    Log("Root directory '"+rootDir+"' set")

    # Create a Reports directory if needed.
    reportDir=Settings().Get("Report Directory", "FanacAnalyzer - Reports")
    reportFilePath=str(os.path.join(rootDir, reportDir))
    if not os.path.isdir(reportFilePath):
        try:
            os.mkdir(reportFilePath)
        except Exception as e:
            LogError(f"***Fatal Error: Attempt to create directory {reportFilePath} yields exception: {e}")
            exit(1)
    if not os.path.isdir(os.path.join(reportFilePath, "Reports by year")):
        os.mkdir(os.path.join(reportFilePath, "Reports by year"))
    Log("Report directory '"+reportFilePath+"' created")

    # Get the control list of specific reports to be run
    # If the list contains only comments, all reports will be run
    reportsToRun=ReadList(InputFilePathname(rootDir, "control-OnlyThisReport.txt"))

    bogusEditors=ReadList(InputFilePathname(rootDir, "control-BogusEditors.txt"))

    # See if the file 'People Canonical Names.txt' exists.  If it does, read it.
    # It is an input like the control files even though FancyAnalyzer is what produces it: it has to be copied over
    # by hand, which is a job worth doing now and again rather than often.
    peopleCanonicalNames={}
    filepathname=InputFilePathname(rootDir, "People Canonical Names.txt")
    if os.path.exists(filepathname):
        with open(filepathname, "r" ,encoding='utf8') as f:
            for line in f:
                loc=line.find("-->")
                if loc > 0:
                    n1=line[:loc-1].strip()
                    n2=line[loc+3:].strip()
                    peopleCanonicalNames[n1]=n2
    else:
        LogError(f"***{os.path.abspath(filepathname)} was not found.  FancyAnalyzer writes it and it has to be copied"
                 f" here by hand; it does not need doing often.  Editors' names will not be canonicalized this run.")

    # If the parameter "Use Saved Fanzine List" does not exist or
    #   if it does exist, but no saved fanzine list.json exists, we read a new list of fanzines
    useSavedList=len(Settings().Get("Use Saved Fanzine List", "")) > 0
    if useSavedList:
        Log(f"{useSavedList=}")
    savedListPathname=os.path.join(rootDir, "Saved Fanzine List.json")  # Like the control files, it belongs in Root Directory
    savedListExists=os.path.exists(savedListPathname)
    if savedListExists:
        Log(f"{savedListExists=}")

    # Every name the Classic page uses for a directory, which is where a fanzine's alternate titles come from.
    # It is filled only when the website is actually read: a run off the saved list has no Classic page to read,
    # and so generates no cross-references.
    classicNames: dict[str, list[str]]={}
    # The directories whose series name came from the page's own <!--name--> comment rather than being inferred
    # from its issue table.  Only those are trustworthy enough to be a cross-reference target.
    headerNamed: set[str]=set()

    # First, determine if we need to read the website.
    # This could because we're not making use of the saved list, or we want to use it, but it does not exist.
    if useSavedList and savedListExists:
        Log("Loading the saved fanzine list", timestamp=True)
        # Say so in the error log too.  This run's reports are as old as the file and, because the Classic page is not
        # read, carry none of the alternate-title cross-references.  They are for working on a report, not for the site.
        LogError(f"***This run used {savedListPathname}, saved {datetime.datetime.fromtimestamp(os.path.getmtime(savedListPathname)):%Y-%m-%d %H:%M},"
                 f" instead of reading fanac.org.  Its reports are that old and have no alternate-title cross-references."
                 f"  Turn the 'Use Saved Fanzine List' setting off before generating anything for publication.")
        with open(savedListPathname, "r", encoding="utf-8") as f:
            fanacIssueList=jsonpickle.decode(f.read())
            Log("Loading complete", timestamp=True)
    else:
        # Read the fanac.org fanzine index page structures and produce a list of all fanzine series directories
        fanacIssueList=FanacOrgReaders.ReadFanacFanzineIssues(rootDir, ReadAllFanacFanzineMainPages(rootDir, classicNames), headerNamed)
        Log("Load of Fanzine list from website complete", timestamp=True)

        # Always save it, whether or not this run was asked to use it.  Writing it only when the setting is on left
        # the file holding whatever was read the last time somebody had the setting on -- one was found eighteen
        # months out of date -- and turning the setting on then silently produced reports from that stale snapshot.
        Log("Saving the fanzine list", timestamp=True)
        try:
            with open(savedListPathname, "w+", encoding="utf-8") as f:
                f.write(jsonpickle.encode(fanacIssueList, indent=2))
            Log("Saving complete", timestamp=True)
        except Exception as e:
            # The list is a convenience, so a failure to save it must not lose a run's worth of reading
            LogError(f"***Could not save the fanzine list to {savedListPathname} ({type(e).__name__}: {e})."
                     f"  The reports are unaffected, but the next run cannot be a saved-list run.")


    # Remove issues which have entries, but don't actually point to anything.
    # These are typically placeholders for issues we don't yet have a scan of.
    fanacIssueList=[x for x in fanacIssueList if x.PageFilename != ""]
    if len(fanacIssueList) == 0:
        Log("Exiting: No fanzines found")
        return

    # A fanzine which changed its name is indexed under one of them only, so work out which other names deserve a
    # "see <the name it is filed under>" line in the alphabetical report.
    crossReferences=BuildAlternateTitleCrossReferences(rootDir, fanacIssueList, classicNames, headerNamed)

    # Sort the list of all fanzines issues by fanzine series name
    fanacIssueList.sort(key=lambda elem: RemoveArticles(elem.SeriesName.casefold()))  # Sorts in place on fanzine name

    def NoNone(s: str) -> str:
        if s is None:
            return ""
        return s

    # Create a dictionary with an entry for every year that turns up in the list of all fanzines
    # The value is a tuple of all the information we need to write a line for that fanzines in the report
    years: defaultdict[int, list[tuple[str, FanzineDate, str, str]]]=defaultdict(list)
    for fz in fanacIssueList:
        # For each fanzine issue, append a tuple describing it to the correct year
        years[fz.FIS.FD.Year].append((fz.IssueName, fz.FIS.FD, fz.DirURL, fz.PageFilename))

    # Generate a year report for every year that has a fanzine.
    for year in years.keys():
        # Sort the year into date order
        years[year].sort(key=lambda x: x[1])
        # Write the year's report
        with open(os.path.join(os.path.join(reportFilePath, "Reports by year"), f"{year} fanac.org Fanzines.txt"), "w+", encoding="utf-8") as f:
            for sel in years[year]:
                try:
                    f.write(f"{sel[0]} || {NoNone(str(sel[1]))} || {sel[2]} || {sel[3]}\n")
                except UnicodeEncodeError as e:
                    LogError(f"UnicodeEncodeError {e} in: {sel}")
                    LogError("   ...skipped")


    # Count the number of pages, issues and PDFs
    Log("Perform the general count", timestamp=True)
    ignorePageCountErrors=ReadList(InputFilePathname(rootDir, "control-Ignore Page Count Errors.txt"))

    # An entry may use "*" to stand for any run of characters, so that one line can cover a fanzine which the site
    # splits into several series: the six MT Voids are named "The MT Void", "MT Void-2000-2009", "MT VOID #1-Pre 1990"
    # and so on, and "*MT Void*" covers the lot.  Only "*" is special -- everything else matches literally, which
    # matters because series names contain brackets and question marks ("FANEWS[CARD]").
    def IgnoredForPageCount(seriesName: str) -> bool:
        for entry in ignorePageCountErrors:
            pattern="".join(".*" if piece == "*" else re.escape(piece) for piece in re.split(r"(\*)", entry))
            if re.fullmatch(pattern, seriesName, re.IGNORECASE):
                return True
        return False
    countsGlobal=FanzineCounts()
    noPageCount: dict[str, int]={}      # Series name -> how many of its issues give no page count
    for fzi in fanacIssueList:
        if fzi.DirURL != "":
            countsGlobal+=fzi.Pagecount
            if os.path.splitext(fzi.PageFilename)[1].lower() == ".pdf":
                countsGlobal.Pdfcount+=1
                countsGlobal.Pdfpagecount+=fzi.Pagecount
            # RawPagecount, not Pagecount: the latter reports a minimum of one page, so testing it for 0 never fired
            # and this check has never once reported anything.
            # The test used to include len(ignorePageCountErrors) > 0 as well, which made emptying the control file
            # switch the check off rather than switch every warning on -- the opposite of what a file called "Ignore
            # Page Count Errors" says.  An empty or missing file now means nothing is ignored.
            if fzi.RawPagecount == 0 and not IgnoredForPageCount(fzi.SeriesName):
                Log(f"{fzi.IssueName} has no page count: {fzi}")
                noPageCount[fzi.SeriesName]=noPageCount.get(fzi.SeriesName, 0)+1

    # The per-issue lines above are buried in the detailed log, so summarize by series.  Each such issue is counted as
    # one page in the totals above -- Pagecount reports a minimum of one -- so this is also the size of that overcount.
    if len(noPageCount) > 0:
        total=sum(noPageCount.values())
        LogError(f"***{Pluralize(total, 'issue')} in {Pluralize(len(noPageCount), 'fanzine')} give no page count on"
                 f" their index page, and so are counted as one page each.  Add a fanzine to"
                 f" control-Ignore Page Count Errors.txt if it is genuinely unpaginated.")
        for series in sorted(noPageCount, key=lambda s: (-noPageCount[s], s)):
            LogError(f"   {series}: {Pluralize(noPageCount[series], 'issue')}")

    # Re-run the previous producing a counts diagnostic file
    Log("Count again with a counts diagnostics file", timestamp=True)
    with open(os.path.join(reportFilePath, "Counts diagnostics.txt"), "w", encoding="utf-8") as f:
        countsSeries=FanzineCounts()
        lines: list[str]=[]  # We want to print everything about this series once we have completed going through the series
        oldseries=fanacIssueList[0].SeriesName
        for fzi in fanacIssueList:

            if fzi.SeriesName != oldseries: # and len(lines) > 0:
                # Dump what we know about the old series
                print(f"{oldseries}      {countsSeries.Issuecount} issues   {countsSeries.Pagecount} pages  ", file=f)
                for line in lines:
                    print(line, file=f)
                lines: list[str]=[]
                countsSeries=FanzineCounts()
            oldseries=fzi.SeriesName # Safe to do because any changes if fz.SeriesName was just handled

            if fzi.DirURL != "":
                countsSeries+=fzi.Pagecount
                if os.path.splitext(fzi.PageFilename)[1].lower() == ".pdf":
                    countsSeries.Pdfcount+=1
                    countsSeries.Pdfpagecount+=fzi.Pagecount
                lines.append(f"      {fzi.Pagecount:<4} {fzi.IssueName}")
            else:
                lines.append(f"Skipped for empty DirURL: {fzi.SeriesName}/{fzi.IssueName}")

        if len(lines) > 0:
            # Dump what we know about the old series
            print(f"{oldseries}  {countsSeries.Issuecount} issues   {countsSeries.Pagecount} pages  ", file=f)
            for line in lines:
                print(line, file=f)

    # Produce a report on the non-PDFed fanzines
    Log("Generate report on non-PDFed fanzines", timestamp=True)
    fanacIssueList.sort(key=lambda elem: elem.DirURL)
    with open(os.path.join(reportFilePath, "Fanzines which are not PDFs.txt"), "w", encoding="utf-8") as f:
        for fzi in fanacIssueList:
            if not ".pdf" in fzi.URL.lower():
                print(f"{fzi.DirURL}/{fzi.IssueName}", file=f)



    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    # Produce various lists of fanzines for upcoming WriteTables
    # List sorted alphabetically, and by date within that
    Log("Begin generating reports", timestamp=True)
    fanacIssueList.sort(key=lambda elem: FlattenTextForSorting(elem.IssueName))  # Sorts in place on fanzine's name with leading articles suppressed
    fanacIssueList.sort(key=lambda elem: elem.FIS.FormatYearMonthDayForSorting())

    timestamp="Indexed as of "+strftime("%Y-%m-%d %H:%M:%S", localtime())+" EST"
    topcounttext=f"{countsGlobal.Issuecount:,} issues consisting of {countsGlobal.Pagecount:,} pages."

    # List of dated issues
    Log("Begin Report: 'Fanzines in date order.txt'", timestamp=True)
    with open(os.path.join(reportFilePath, "Fanzines in date order.txt"), "w", encoding="utf-8") as f:
        for fzi in fanacIssueList:
            f.write(f"{fzi.FIS.DateStr} -- {fzi} {fzi.Pagecount}pp   {fzi.FanzineType}   {fzi.Series.Keywords}\n")

    datedList=[f for f in fanacIssueList if not f.FIS.IsEmpty()]

    # Note that because things are sorted by date, for a given month+year, things with no day sort before things with a day
    report="Chronological_Listing_of_Fanzines.html"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        WriteHTMLTable(os.path.join(reportFilePath, report),
                       datedList,
                       fButtonText=lambda fz: ChronButtonText(fz),
                       #
                       fGroupText=lambda fz: fz.FIS.MonthYear,
                       includeRowHeaderCounts=True,
                       #
                       fRowText=lambda fz: fz.IssueName,
                       fRowAnnot=lambda fz: f"ed. {fz.Editor}&nbsp;&nbsp;&nbsp;{Pluralize(fz.Pagecount, 'page')}",
                       #
                       topCountText=topcounttext+"\n"+timestamp+"\n",
                       #
                       reportFilename='control-Header (Fanzine, chronological).html')
        Log(f"Complete: {report}", timestamp=True)

    report="Chronological Listing of Fanzines.txt"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        WriteTxtTable(os.path.join(reportFilePath, report),
                      datedList,
                      fRowText=lambda fz: fz.IssueName,
                      fGroupText=lambda fz: fz.FIS.MonthYear,
                      topCountText=topcounttext+"\n"+timestamp+"\n")
        Log(f"Complete: {report}", timestamp=True)

    # List of undated issues
    report="Undated Fanzine Issues.html"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        undatedList=[f for f in fanacIssueList if f.FIS.IsEmpty()]
        WriteHTMLTable(os.path.join(reportFilePath, report),
                       undatedList,
                       fRowText=lambda fz: fz.IssueName,
                       # Every issue here is undated, so they all belong to one group and the text is a constant.
                       # WriteHTMLTable requires an fGroupText, and whatever it returns is printed as the heading.
                       fGroupText=lambda fz: "Undated",
                       topCountText=timestamp,
                       reportFilename="control-Header (Undated).html")

        Log(f"Complete: {report}", timestamp=True)


    # Generate a list of all the newszines (in lower case)
    # This takes names from the file control-newszines.txt and adds fanzines tagged as newszines on their series index page

    # Read the control-newszines.txt file
    newszinesSet=set([x.casefold() for x in ReadList(InputFilePathname(rootDir, "control-newszines.txt"), isFatal=True)])

    # Add in the newszines discovered in the <h2> blocks
    newszinesFromH2Set=set([fii.SeriesName.casefold() for fii in fanacIssueList if "newszine" in fii.Taglist or fii.FanzineType.lower() == "newszine"])
    with open(os.path.join(reportFilePath, "Items identified as newszines one way or another.txt"), "w+", encoding="utf-8") as f:
        newszinesFromH2List=sorted(list(newszinesFromH2Set))
        for nz in newszinesFromH2List:
            f.write(nz+"\n")

    newszinesSet=newszinesSet.union(newszinesFromH2Set)

    # Make up a lists of newszines and non-newszines
    allzinesSet=set([fx.SeriesName.casefold() for fx in fanacIssueList])

    with open(os.path.join(reportFilePath, "Items identified as non-newszines.txt"), "w+", encoding="utf-8") as f:
        nonNewszines=sorted(list(allzinesSet.difference(newszinesSet)))
        for nnz in nonNewszines:
            f.write(nnz+"\n")

    listOfNewszines=sorted(list(newszinesSet))      # Sorted, for the report written below
    for fz in fanacIssueList:
        if fz.SeriesName.casefold() in newszinesSet:    # The set, not the sorted list: this runs once per issue over thousands of series
            fz.FanzineType="newszine"

    # Count the number of issue and pages of all fanzines and of just newszines
    newsCount=FanzineCounts()
    for fz in fanacIssueList:
        if fz.FanzineType == "newszine" and fz.PageFilename != "":
            newsCount+=fz
            if os.path.splitext(fz.PageFilename)[1].lower() == ".pdf":
                newsCount.Pdfcount+=1

    newszines=[x+"\n" for x in listOfNewszines]
    with open(os.path.join(reportFilePath, "Items identified as newszines (Should I drop this).txt"), "w+", encoding="utf-8") as f:
        f.writelines(newszines)


    # List of dated issues
    with open(os.path.join(reportFilePath, "Newszines in date order.txt"), "w", encoding="utf-8") as f:
        for fzi in fanacIssueList:
            if fzi.FanzineType.lower() == "newszine":
                f.write(f"{fzi.FIS.DateStr} -- {fzi} {fzi.Pagecount}pp   {fzi.FanzineType}   {fzi.Series.Keywords}\n")

    # Both of the newszine reports are headed with the newszine counts, not the counts for all fanzines,
    # so this is computed out here where either of them can reach it whichever ones are selected to run.
    newscountText=f"{newsCount.Issuecount:,} issues consisting of {newsCount.Pagecount:,} pages."

    report="Chronological_Listing_of_Newszines.html"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        WriteHTMLTable(os.path.join(reportFilePath, report),
                       fanacIssueList,
                       fSelector=lambda fz: fz.FanzineType.lower() == "newszine",
                       fGroupText=lambda fz: fz.FIS.MonthYear,
                       fButtonText=lambda fz: ChronButtonText(fz),
                       fRowText=lambda fz: fz.IssueName,
                       fRowAnnot=lambda fz: f"ed. {fz.Editor}&nbsp;&nbsp;&nbsp;{Pluralize(fz.Pagecount, 'page')}",
                       topCountText=newscountText+"\n"+timestamp+"\n",
                       reportFilename="control-Header (Newszine).html")
        Log(f"Complete: {report}", timestamp=True)

    report="Chronological Listing of Newszines.txt"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        WriteTxtTable(os.path.join(reportFilePath, report),
                      datedList,
                      fSelector=lambda fz: fz.FanzineType.lower() == "newszine",
                      fRowText=lambda fz: fz.IssueName,
                      fGroupText=lambda fz: fz.FIS.MonthYear,
                      topCountText=newscountText+"\n"+timestamp+"\n")

        Log(f"Complete: {report}", timestamp=True)

    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    # Generate Alphabetic lists by Fanzine title
    topcounttext=f"{countsGlobal.Issuecount:,} issues consisting of {countsGlobal.Pagecount:,} pages."

    # Generate lists by title
    SortFanacIssueListByTitle(fanacIssueList)

    report="Alphabetical Listing of Fanzines.txt"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        WriteTxtTable(os.path.join(reportFilePath, report),
                      fanacIssueList,
                      fRowText=lambda fz: fz.IssueName,
                      fGroupText=lambda fz: fz.SeriesName,
                      fRowHeaderSelect=lambda fz: fz.Series.DirURL+" "+fz.SeriesName+fz.SeriesEditor,   # See the HTML listing below
                      topCountText=topcounttext+"\n"+timestamp+"\n",
                      crossReferences=crossReferences)
        Log(f"Complete: {report}", timestamp=True)

    report="Alphabetical_Listing_of_Fanzines.html"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        WriteHTMLTable(os.path.join(reportFilePath, report),
                       fanacIssueList,
                       fGroupURL=lambda fz: fz.Series.URL,
                       fButtonText=lambda fz: AlphaButtonText(fz),
                       fGroupText=lambda fz: fz.SeriesName,
                       fGroupAnnot=lambda fz: AnnotateSmallLine(fz.SeriesEditor)+AnnotateClub(fz),
                       # What makes a fanzine one fanzine is its directory rather than its name: fanac.org
                       # holds two different fanzines called Warp, one the New Zealand clubzine and one
                       # Montreal's, and both pages give the editor as "various", so a key of the name and the
                       # editor ran the two of them together under a single heading.  The directory is added to
                       # that key rather than replacing it, so that a block can only ever come apart, never run
                       # together: a Collection page makes a series of each of its issues, and all of those
                       # share the one directory.  A fanzine held in two directories -- a one-shot filed both
                       # under its editor and in a decade's one-shots -- now gets a block for each, which is
                       # where its issues really are.
                       fRowHeaderSelect=lambda fz: fz.Series.DirURL+" "+fz.SeriesName+fz.SeriesEditor,
                       fRowText=lambda fz: fz.IssueName,
                       fRowAnnot=lambda fz: AnnotateDate(fz),
                       topCountText=topcounttext+"\n"+timestamp+"\n",
                       crossReferences=crossReferences,
                       reportFilename="control-Header (Fanzine, alphabetical).html",
                       inAlphaOrder=True,
                       skipOffscreenRows=True)

        Log(f"Complete: {report}", timestamp=True)


    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    # Generate a list of fanzine series sorted by country
    # For this, we don't actually want a list of individual issues, so we need to collapse fanacIssueList into a fanzineSeriesList
    # FanacIssueList is a list of FanzineIssueInfo objects.  We will read through them all and create a dictionary keyed by fanzine series name with the country as value.

    # Create a properly ordered flat list suitable for WriteTable
    bodyRowGroupBy=lambda elem: FlattenTextForSorting(elem.Series.SeriesName.strip())
    fanacIssueList.sort(key=bodyRowGroupBy)   # Sort by series name
    fanacIssueList.sort(key=lambda elem: elem.Locale.CountryName.lower())      # Sort by country


    report="Series_by_Country.html"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        WriteHTMLTable(os.path.join(reportFilePath, report),
                       fanacIssueList,
                       fBodyURL=lambda elem: elem.Series.DirURL,
                       fButtonText=lambda elem: CapIt(elem.Locale.CountryName),
                       #
                       fGroupText=lambda elem: CapIt(elem.Locale.CountryName),
                       includeRowHeaderCounts=True,
                       #
                       fRowText=lambda elem: elem.Series.SeriesName,
                       fRowBodyGroupBy=bodyRowGroupBy,
                       showDuplicateBodyRows=False,
                       #
                       topCountText=timestamp,
                       reportFilename="control-Header (Fanzine, by country).html",
                       inAlphaOrder=True)

        Log(f"Complete: {report}", timestamp=True)

    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    # Generate lists by editor
    # For this pair of reports, we need to create a modified fanacIssueList, duplicating entries for all issues with multiple editors
    fanacIssueListByEditor: list[FanzineIssueInfo]=[]
    for fz in fanacIssueList:
        # We expand this FanzineIssueInfo into one for each editor.
        # We store the original editor list in the _Temp member used for such kludgey purposes
        eds=UnscrambleListOfNames(fz.Editor)
        for i, ed in enumerate(eds):
            if ed in peopleCanonicalNames:
                eds[i]=peopleCanonicalNames[ed]

        if len(eds) > 1:
            for ed in eds:
                fz2=fz.DeepCopy()
                fz2.Temp=fz.Editor
                fz2.Editor=ed.strip()
                fanacIssueListByEditor.append(fz2)
        else:
            if len(fz.Editor) > 0:      # In a by-editor listing, missing editors are uninteresting
                fz.Editor=eds[0].strip()
                fanacIssueListByEditor.append(fz)

    # Sort the Alphabetic lists by Editor
    fanacIssueListByEditor.sort(key=lambda elem: elem.FIS.FormatYearMonthForSorting())
    fanacIssueListByEditor.sort(key=lambda elem: FlattenTextForSorting(elem.SeriesName.strip()))  # Sorts in place on fanzine's name with leading articles suppressed
    # Note that this must walk fanacIssueListByEditor and not fanacIssueList: an issue with several editors was
    # expanded into one DeepCopy per editor just above, and those copies exist only in fanacIssueListByEditor.
    for fz in fanacIssueListByEditor:
        if fz.Editor.endswith(" et al"):    # Some editors are listed like "Damon Knight et al" For the By Editor reports, we don't want the et al to appear.
            fz.Editor=fz.Editor.removesuffix(" et al")
    fanacIssueListByEditor.sort(key=lambda elem: FlattenPersonsNameForSorting(elem.Editor.strip()))  # Sorts by editor

    # Remove those editors we have skipped in control-BogusEditors.txt
    fanacIssueListByEditor=[fz for fz in fanacIssueListByEditor if fz.Editor.strip() not in bogusEditors ]

    report="Alphabetical_Listing_of_Fanzines_by_Editor.html"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        WriteHTMLTable(os.path.join(reportFilePath, report),
                       fanacIssueListByEditor,
                       fButtonText=lambda fz: FlattenPersonsNameForSorting(fz.Editor)[0].upper(),
                       #
                       fGroupText=lambda fz: fz.Editor,
                       fCompareRowHeaderText=lambda s1, s2: FlattenPersonsNameForSorting(s1) == FlattenPersonsNameForSorting(s2),
                       includeRowHeaderCounts=True,
                       #
                       fRowText=lambda fz: fz.IssueName,
                       fRowAnnot=lambda fz: Pluralize(fz.Pagecount, 'page', Spacechar="&nbsp;"),
                       #
                       topCountText=topcounttext+"\n"+timestamp+"\n",
                       reportFilename="control-Header (Fanzine, by editor).html",
                       inAlphaOrder=True)
        Log(f"Complete: {report}", timestamp=True)

    report="Alphabetical_Listing_of_Fanzine_Series_by_Editor.html"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        WriteHTMLTable(os.path.join(reportFilePath, report),
                       fanacIssueListByEditor,
                       fBodyURL=lambda fz: fz.Series.DirURL,
                       fButtonText=lambda fz: FlattenPersonsNameForSorting(fz.Editor)[0].upper(),
                       #
                       fGroupText=lambda fz: fz.Editor,
                       fCompareRowHeaderText=lambda s1, s2: FlattenPersonsNameForSorting(s1) == FlattenPersonsNameForSorting(s2),
                       includeRowHeaderCounts=True,
                       #
                       fRowBodyGroupBy=lambda fz: f"{fz.Series.SeriesName.strip()}:{fz.Editor.strip()}",
                       fRowText=lambda fz: fz.SeriesName,
                       showDuplicateBodyRows=False,
                       #
                       topCountText=topcounttext+"\n"+timestamp+"\n",
                       reportFilename="control-Header (Fanzine, by editor).html",
                       inAlphaOrder=True)
        Log(f"Complete: {report}", timestamp=True)

    # Sort the Alphabetic lists by Editor, but with fanzines in date order
    fanacIssueListByEditor.sort(key=lambda elem: elem.FIS.FormatYearMonthForSorting())
    fanacIssueListByEditor.sort(key=lambda elem: FlattenPersonsNameForSorting(elem.Editor))  # Sorts by editor

    report="Chronological_Listing_of_Fanzines_by_Editor.html"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        WriteHTMLTable(os.path.join(reportFilePath, report),
                       fanacIssueListByEditor,
                       fButtonText=lambda fz: FlattenPersonsNameForSorting(fz.Editor)[0].upper(),
                       #
                       fGroupText=lambda fz: fz.Editor,
                       fCompareRowHeaderText=lambda s1, s2: FlattenPersonsNameForSorting(s1) == FlattenPersonsNameForSorting(s2),
                       includeRowHeaderCounts=True,
                       #
                       fRowText=lambda fz: fz.IssueName,
                       fRowAnnot=lambda fz: f"{fz.FIS.FD};&nbsp;&nbsp; {Pluralize(fz.Pagecount, 'page', Spacechar='&nbsp;')}",
                       #
                       topCountText=topcounttext+"\n"+timestamp+"\n",
                       reportFilename="control-Header (Fanzine, by editor).html",
                       inAlphaOrder=True)
        Log(f"Complete: {report}", timestamp=True)

    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    # Debug: Generate lists of fanzines with odd names.  These should be checked for errors.
    # Note that we're being real simple and picky here!

    # Read through the alphabetic list and generate a flag file of cases where the issue name doesn't match the serial name
    # This function is used only in the lambda expression following immediately afterwards.
    def OddNames(n1: str, n2: str) -> bool:
        n1=RemoveArticles(n1).casefold().strip()
        n2=RemoveArticles(n2).casefold().strip()
        # We'd like them to match to the length of the shorter name
        length=min(len(n1), len(n2))
        return n1[:length] != n2[:length]

    report="Fanzines with odd names.txt"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        WriteTxtTable(os.path.join(reportFilePath, report),
                      fanacIssueList,
                      fRowText=lambda fz: fz.IssueName,
                      fGroupText=lambda fz: fz.SeriesName,
                      topCountText=timestamp+"\n",
                      fSelector=lambda fx: OddNames(fx.IssueName, fx.SeriesName))
        Log(f"Complete: {report}", timestamp=True)


    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    # The tags the index pages carry, and the master list they are supposed to come from
    report="tags.txt"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        WriteTagsReport(os.path.join(reportFilePath, report), timestamp)
        Log(f"Complete: {report}", timestamp=True)


    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    # More general stuff: statistics and the like
    # Count the number of distinct fanzine names (not issue names, but names of runs of fanzines.)
    # Create a set of all fanzines run names (the set to eliminate suploicates) and then get its size.
    fzCount=len(set([fz.SeriesName.casefold() for fz in fanacIssueList]))
    nzCount=len(set([fz.SeriesName.casefold() for fz in fanacIssueList if fz.FanzineType == "newszine"]))

    # Print to the console and also the statistics file
    Log("\n")
    Log(f"All fanzines: Titles: {fzCount:,}  Issues: {countsGlobal.Issuecount:,}  Pages: {countsGlobal.Pagecount:,}  PDFs: {countsGlobal.Pdfcount:,}")
    Log(f"Newszines:  Titles: {nzCount:,}  Issues: {newsCount.Issuecount:,}  Pages: {newsCount.Pagecount:,}  PDFs: {newsCount.Pdfcount:,}")
    Log(f"All PDF fanzines: Issues: {countsGlobal.Pdfcount:,}   Pages: {countsGlobal.Pdfpagecount:,}")
    # for selectedYear in selectedYears:
    #     Log(f"{selectedYear[0]} Fanzines: {selectedYear[1]}")

    with open(os.path.join(reportFilePath, "Statistics.txt"), "w+", encoding="utf-8") as f:
        print(timestamp, file=f)
        print(f"All fanzines: Titles: {fzCount:,}  Issues: {countsGlobal.Issuecount:,}  Pages: {countsGlobal.Pagecount:,}  PDFs: {countsGlobal.Pdfcount:,}", file=f)
        print(f"Newszines:  Titles: {nzCount:,}  Issues: {newsCount.Issuecount:,}  Pages: {newsCount.Pagecount:,}  PDFs: {newsCount.Pdfcount:,}", file=f)
        print(f"All PDF fanzines: Issues: {countsGlobal.Pdfcount:,}   Pages: {countsGlobal.Pdfpagecount:,}", file=f)
        yearcounts: list[tuple[int, int]]=[]
        for year, val in years.items():
            if year is None:
                year=0
            yearcounts.append((year, len(val)))
        yearcounts.sort(key=lambda x: x[0])
        for year, count in yearcounts:
            print(f"{year} Fanzines: {count}", file=f)

    report="Fanzines with odd page counts.txt"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        WriteTxtTable(os.path.join(reportFilePath, report),
                      fanacIssueList,
                      fRowText=lambda fz: fz.IssueName,
                      fGroupText=lambda fz: fz.SeriesName,
                      topCountText=timestamp,
                      fSelector=lambda fz: fz.Pagecount > 250)
        Log(f"Complete: {report}", timestamp=True)

    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    # The two whole-number reports: which issues a series is missing, and which series we cannot tell about
    # because the page's numbering cannot be read.  Both come out of a single pass over the series.
    neededNumbering, annoyingNumbering=AnalyzeSeriesNumbering(fanacIssueList)

    report="Fanzines Needed to Complete a Series.html"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        # The row text is looked up by the series' URL because WriteHTMLTable's lambdas are handed only the issue.
        rowText={fz.Series.DirURL: text for fz, text, _ in neededNumbering}
        rowHeld={fz.Series.DirURL: held for fz, _, held in neededNumbering}
        seriesList=sorted([fz for fz, _, _ in neededNumbering], key=SeriesSortKey)
        WriteHTMLTable(os.path.join(reportFilePath, report),
                       seriesList,
                       # The link belongs on the fanzine's name in the heading, not on the list of numbers:
                       # an empty URL gets FormatLink to leave the row's text as plain text.
                       fBodyURL=lambda fz: "",
                       fButtonText=SeriesButtonText,
                       #
                       fGroupURL=lambda fz: fz.Series.DirURL,
                       fGroupText=lambda fz: fz.Series.SeriesName,
                       fRowHeaderSelect=lambda fz: fz.Series.DirURL+" "+fz.Series.SeriesName,   # As in the alphabetical listing
                       includeRowHeaderCounts=False,
                       #
                       fRowText=lambda fz: "missing "+rowText[fz.Series.DirURL],
                       # How many issues the series' numbering does account for, annotated the way the other
                       # reports annotate a row: a parenthesis in small type after the row's own text.
                       fRowAnnot=lambda fz: f"have:&nbsp;{Pluralize(rowHeld[fz.Series.DirURL], 'issue')}",
                       #
                       topCountText=f"{len(seriesList):,} fanzine series with gaps in the whole numbers.\n"+timestamp+"\n",
                       reportFilename="control-Header (Needed to complete a series).html",
                       inAlphaOrder=True)
        Log(f"Complete: {report}", timestamp=True)

    report="Fanzines Series with Annoying Numbering.html"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        rowText={fz.Series.DirURL: text for fz, text in annoyingNumbering}
        seriesList=sorted([fz for fz, _ in annoyingNumbering], key=SeriesSortKey)
        WriteHTMLTable(os.path.join(reportFilePath, report),
                       seriesList,
                       # As above: the heading carries the link, the description of the problem does not.
                       fBodyURL=lambda fz: "",
                       fButtonText=SeriesButtonText,
                       #
                       fGroupURL=lambda fz: fz.Series.DirURL,
                       fGroupText=lambda fz: fz.Series.SeriesName,
                       fRowHeaderSelect=lambda fz: fz.Series.DirURL+" "+fz.Series.SeriesName,   # As in the alphabetical listing
                       includeRowHeaderCounts=False,
                       #
                       fRowText=lambda fz: rowText[fz.Series.DirURL],
                       #
                       topCountText=f"{len(seriesList):,} fanzine series whose whole numbers cannot be read.\n"+timestamp+"\n",
                       reportFilename="control-Header (Annoying numbering).html",
                       inAlphaOrder=True)
        Log(f"Complete: {report}", timestamp=True)

    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    # Compute counts of issues and series by decade.
    # We get the issue numbers by simply going through the list and adding one to the appropriate decade.
    # For series, we create a set of series found for that decade

    # issueDecadeCount and seriesDecadeCount are  dictionaries keyed by decade: 190, 191, ...199, 200...
    # For issueDecadeCount, the value is a count for that decade
    # For seriesDecadeCount, the value is a set of series names which we will count in the end.
    issueDecadeCount: dict[int, int]={}
    seriesDecadeCount: dict[int, Set[str]]={}
    for issue in fanacIssueList:
        year=0
        if issue.FIS is not None and issue.FIS.Year is not None:
            year=issue.FIS.Year
        decade=math.floor(year/10)

        issueDecadeCount.setdefault(decade, 0)
        seriesDecadeCount.setdefault(decade, set())

        issueDecadeCount[decade]+=1
        seriesDecadeCount[decade].add(issue.SeriesName)

    # Print the report
    with open(os.path.join(reportFilePath, "Decade counts.txt"), "w+", encoding="utf-8") as f:
        f.write(str(datetime.date.today())+"\n")
        f.write("Counts of fanzines and fanzine series by decade\n\n")
        f.write(" Decade  Series  Issues\n")
        decades=sorted([x for x in issueDecadeCount.keys()])
        for decade in decades:
            counts=f"{len(seriesDecadeCount[decade]):5}   {issueDecadeCount[decade]:5}"
            if decade == 0:
                print(f"undated   {counts}", file=f)
            else:
                print(f"  {decade:3}0s   {counts}", file=f)

    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    # Generate lists of mailings
    # Files are created in reports/APAs
    mailingsCSVFile=Settings().Get("mailings csv file", "mailings.csv")

    with open(os.path.join(rootDir, mailingsCSVFile), 'w', newline="", encoding="utf-8") as csvfile:
        filewriter=csv.writer(csvfile, delimiter=',', quotechar='"', escapechar=r'£', quoting=csv.QUOTE_MINIMAL)

        columnheaders=["IssueName", "Series", "SeriesName", "DisplayName", "DirURL", "PageName", "FIS", "Locale", "PageCount", "Editor", "TagList", "Mailings"]
        filewriter.writerow(columnheaders)

        for issue in fanacIssueList:
            # Select only issues which have an entry in the mailings column
            if len(issue.Mailings) > 0:
                for mailing in issue.Mailings:
                    filewriter.writerow([issue.IssueName, issue.Series, issue.SeriesName, issue.DisplayName, issue.DirURL, issue.PageFilename, issue.FIS, issue.Locale, issue.Pagecount, issue.Editor, issue.Taglist, mailing])

    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    # The Great Index staging CSV: one row per fanzine issue, using the columns shared with the other Great Index
    # source extracts (so the per-source CSVs line up for the merge) plus three fanac-only extras -- the issue's URL,
    # its display name and its tags.  Editor names and country are taken raw from fanac; People and country authority
    # is applied later in the merge phase, not here.  code, code_group and comment have no fanac equivalent and stay
    # blank so the column layout still matches the other extracts.
    report="Great Index"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        greatIndexCSVFile=Settings().Get("great index csv file", "Fanac.csv")

        with open(os.path.join(reportFilePath, greatIndexCSVFile), 'w', newline="", encoding="utf-8-sig") as csvfile:
            filewriter=csv.writer(csvfile, quoting=csv.QUOTE_MINIMAL)

            columnheaders=["title", "1st Editor", "Editor 2", "Editor 3", "Editor 4", "Multiple Editors", "country", "number", "date", "code", "code_group", "pages", "apa", "mailing", "comment", "url", "display name", "tags", "link text", "collection"]
            filewriter.writerow(columnheaders)

            # Fanac usually separates several editors cleanly, with a slash (sometimes a comma or ampersand).  The first
            # four editors get their own columns; any beyond the fourth spill into "Multiple Editors".  The whole string
            # goes to "Multiple Editors" instead (leaving the four columns blank) when it is fanac's "various" placeholder
            # or joins names with the word "and" -- "and" often shares a surname (e.g. "Len and June Moffatt") and so
            # can't be split into clean single names.
            editorSep=re.compile(r"\s*[,/&]\s*")

            # Issues whose names look like double issues, but aren't
            notDoubleIssues=[x.casefold() for x in ReadList(InputFilePathname(rootDir, "control-NotDoubleIssues.txt"), isFatal=True)]

            for issue in fanacIssueList:
                # Fall back to the series editor when the issue itself names none.
                editor=issue.Editor if issue.Editor != "" else issue.Series.Editor
                editor=editor.strip()
                eds=["", "", "", ""]
                multipleEditors=""
                if editor.lower() == "various" or re.search(r"\band\b", editor, re.IGNORECASE):
                    multipleEditors=editor
                elif editor != "":
                    parts=[p.strip() for p in editorSep.split(editor) if p.strip() != ""]
                    for i in range(min(4, len(parts))):
                        eds[i]=parts[i]
                    if len(parts) > 4:
                        multipleEditors="; ".join(parts[4:])

                # Split the FIS into its serial (number) and date parts, each blank when absent.
                fis=issue.FIS
                number=str(fis.FS).strip() if fis is not None and not fis.FS.IsEmpty() else ""
                date=str(fis.FD).strip() if fis is not None and not fis.FD.IsEmpty() else ""
                # A double issue gets all its numbers, e.g., "#195-196"
                if issue.Temp and not any(x in issue.IssueName.casefold() for x in notDoubleIssues):
                    number=issue.Temp

                pages=issue.RawPagecount if issue.RawPagecount > 0 else ""
                # issue.URL is built with os.path.join, which puts a Windows backslash at the directory boundary; a URL
                # needs forward slashes.
                url=issue.URL.replace("\\", "/") if issue.PageFilename != "" else ""

                # Each fanac mailing is "<apa name> <mailing number>" (the name may itself contain spaces, e.g.
                # "Shadow FAPA 6").  Split them into the apa and mailing columns, keeping the two lists in step for the
                # rare issue that was in more than one mailing.  Spellings are left raw; canonicalization waits for the merge.
                apas=[]
                mailingNums=[]
                for m in issue.Mailings:
                    toks=m.split()
                    if len(toks) >= 2:
                        apas.append(" ".join(toks[:-1]))
                        mailingNums.append(toks[-1])
                    elif len(toks) == 1:
                        apas.append(toks[0])
                        mailingNums.append("")
                # A Fantasy Rotator's number is also the number of the Cult mailing it was in, which fanac.org rarely lists.
                if issue.SeriesName == "Fantasy Rotator" and number != "" and "CULT" not in apas:
                    apas.append("CULT")
                    mailingNums.append(number.removeprefix("#"))
                apa="; ".join(apas)
                mailing="; ".join(mailingNums)

                tags="; ".join(issue.Taglist)
                # Every fanzine in a Collection, such as 1960s_One_Shots, is a series of its own
                collection="yes" if issue.Series.AlphabetizeIndividually else ""

                filewriter.writerow([issue.SeriesName, eds[0], eds[1], eds[2], eds[3], multipleEditors,
                                     issue.Locale.CountryName, number, date, "", "", pages, apa, mailing, "", url,
                                     issue.DisplayName, tags, issue.IssueName, collection])

                # A crossover/joint issue names a second fanzine after an '&' or '/', each with its own
                # number -- e.g. "Beagle's World Revisited 27 & G'nel 48".  The row above is the first
                # zine (this page's series, serial #27); emit the second zine (G'nel #48) as its own
                # Great Index row, sharing this issue's scan, editors, date and mailing.  Only fires when
                # the part after the separator is itself a named zine with a number (so "Checkpoint 4 & 5"
                # and a trailing mailing like "FAPA 157" do not).
                xover=re.match(r"^.*?\S\s+\d[\w.]*\s*[&/]\s*(?P<name>\S.*?)\s+(?P<num>\d[\w.]*)\s*$", issue.IssueName)
                if xover is not None and re.search(r"[A-Za-z]", xover.group("name")):
                    xname=xover.group("name").strip()
                    xnum=str(FanzineSerial().Match(xover.group("num")))
                    xdisplay=(xname+" "+date+"  "+xnum).strip() if date else (xname+"  "+xnum)
                    filewriter.writerow([xname, eds[0], eds[1], eds[2], eds[3], multipleEditors,
                                         issue.Locale.CountryName, xnum, date, "", "", pages, apa, mailing, "", url,
                                         xdisplay, tags, issue.IssueName, ""])

        Log(f"Complete: {report}", timestamp=True)

    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    #-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
    # The APA mailing pages.  (This was the separate FanacMailings program until 2026-09-17.)
    # It is a whole family of pages rather than a single file, so it lives in its own module and gets its own subdirectory.
    report="APA mailings"
    if len(reportsToRun) == 0 or report in reportsToRun:
        Log(f"Begin Report: '{report}'", timestamp=True)
        GenerateMailingsReports(fanacIssueList, rootDir, os.path.join(reportFilePath, "APAs"))
        Log(f"Complete: {report}", timestamp=True)

    Log("FanacAnalyzer has Completed.")

    LogClose()


# Series with fewer than this many issues are not tested for orderly numbering.  A one- or two-issue series
# says nothing about whether its numbering runs in order, and listing them all would bury the pages which can
# actually be fixed.
gMinIssuesToTestNumbering=3


# ====================================================================================
# The jump-button letter (and the sort key) for a report whose rows are fanzine series rather than issues.
def SeriesSortKey(fz: FanzineIssueInfo) -> str:
    return FlattenTextForSorting(fz.Series.SeriesName, RemoveLeadingArticles=True).strip()


def SeriesButtonText(fz: FanzineIssueInfo) -> str:
    key=SeriesSortKey(fz)
    return key[0].upper() if key != "" else "?"


# ====================================================================================
# Break an ascending list of numbers into the runs a reader can take in at a glance: [4, 5, 8, 9, 10, 13]
# becomes ["4-5", "8-10", "13"].  Returned in pieces rather than as one string so that a caller which has to
# label each of them -- the volume reports write "V2.3-5" -- can do so.  A prefix, if one is given, goes on
# each number rather than on each run, which is how an issue number is written: "#8-#10", not "#8-10".
def CompressRuns(nums: list[int], prefix: str="") -> list[str]:
    runs: list[str]=[]
    i=0
    while i < len(nums):
        j=i
        while j+1 < len(nums) and nums[j+1] == nums[j]+1:
            j+=1
        runs.append(f"{prefix}{nums[i]}" if j == i else f"{prefix}{nums[i]}-{prefix}{nums[j]}")
        i=j+1
    return runs


# ====================================================================================
# What whole numbers a Whole cell stands for.  A plain number is itself, and a combined issue written "7-8"
# is both of them, so that neither is asked for as missing.  Anything else -- a half-number like 12.5, a 4a
# -- stands for none of them: it is a real issue of the series, so it cannot be called missing, but neither
# does it fill a gap in the numbering.
def WholeNumbersIn(whole: str) -> list[int]:
    if re.match(r"^[0-9]+$", whole) is not None:
        return [int(whole)]
    m=re.match(r"^([0-9]+) *- *([0-9]+)$", whole)
    if m is not None:
        first, last=int(m.groups()[0]), int(m.groups()[1])
        if first <= last:
            return list(range(first, last+1))
    return []


# ====================================================================================
# The whole numbers a page's rows account for, and whatever is wrong with the way they run.  Returns the
# number each readable Whole cell starts at in page order, every number we hold an issue for, and the faults
# -- each of which makes the numbering unreadable, so a series with any of them gets no gap analysis.  Both
# are reported rather than just the first: a page can have both, and whoever fixes it wants to see them together.
def ReadWholeNumbers(rows: list[FanacOrgReaders.NumberingRow]) -> tuple[list[int], set[int], list[str]]:
    covered=[(row, WholeNumbersIn(row.Whole)) for row in rows if row.Whole != ""]
    nums=[cell[0] for _, cell in covered if len(cell) > 0]
    # A row with no file behind it is an issue the page lists but the site does not hold -- Viper's page
    # lists its 8 -- so its number counts towards the order the numbering runs in, but not towards the
    # issues we have: the point of the report is to say which issues we still want.
    present={num for row, cell in covered if row.Held for num in cell}

    faults: list[str]=[]
    repeats=sorted([num for num, count in Counter(nums).items() if count > 1])
    if len(repeats) > 0:
        faults.append(f"used more than once: {', '.join(str(num) for num in repeats)}")

    # Reading down the page, a whole number smaller than one above it is an inversion.  Skipped numbers are fine.
    inversions=[f"{prev} then {num}" for prev, num in zip(nums, nums[1:]) if num < prev]
    if len(inversions) > 0:
        faults.append(f"out of order: {'; '.join(inversions)}")

    return nums, present, faults


# ====================================================================================
# The highest whole number a page's rows reach, whether or not we hold the issue: a row the page lists with
# nothing to read still tells us the series ran that far, so the gaps below it are gaps we want filling.
def HighestNumbered(rows: list[FanacOrgReaders.NumberingRow]) -> int:
    return max([num for row in rows for num in WholeNumbersIn(row.Whole)], default=0)


# ====================================================================================
# The part of an issue's name which is the fanzine's name rather than which issue it is: "Obsessions 12",
# "Obsessions #13" and "Obsessions February 1980" all come back "obsessions", and "Subsessions 1" does not.
# Spaces and punctuation come off too, so that the "JoHn:re" of one row and the "JoHn Re" of the next are
# recognized as the same fanzine.  A fanzine with a number in its name -- File 770 -- loses part of the name
# as well, which does not matter: all we do with these is compare them with each other, and a page's rows
# and its series name all lose the same part.
def IssueBaseName(name: str) -> str:
    # The designation begins at the first number, with or without the #, No. or Vol. which introduces it...
    m=re.search(r"[ ,]+((#|no|nos|num|v|vol|whole)\.? *)?[0-9]", name.strip(), re.IGNORECASE)
    if m is not None:
        name=name[:m.start()]
    # ...or, for an issue which is dated rather than numbered, at the month or the season.
    m=re.search(r"[ ,]+(january|february|march|april|may|june|july|august|september|october|november|december"
                r"|jan|feb|mar|apr|jun|jul|aug|sept|sep|oct|nov|dec|spring|summer|autumn|fall|winter)\.?(?![a-z])",
                name, re.IGNORECASE)
    if m is not None:
        name=name[:m.start()]
    return FlattenTextForSorting(name, RemoveLeadingArticles=True).replace(" ", "")


# ====================================================================================
# Some pages carry more than the fanzine they are about: Obsessions has a single issue of Subsessions in the
# middle of it, Mimosa a string of supplements, Quandry a pair of bound volumes.  Those issues are numbered
# in their own right, and their numbers land in the page's Whole column, where they read as faults in the
# numbering of the fanzine the page is about.  Returns the rows which are named for the series itself, or
# None if there is nothing to set aside (they all are) or if they are too few to be what the page is mostly
# about, which is the case on a page carrying two fanzines of comparable size -- Phanny and Phanteur share
# one -- where there is no saying which of them the numbering ought to be read as.
def RowsNamedForTheSeries(seriesName: str, rows: list[FanacOrgReaders.NumberingRow]) -> list[FanacOrgReaders.NumberingRow]|None:
    name=IssueBaseName(seriesName)
    if name == "":
        return None
    named=[row for row in rows if IssueBaseName(row.IssueName) == name]
    if len(named) == len(rows) or 2*len(named) <= len(rows):
        return None
    return named


# ====================================================================================
# A page which numbers its issues straight through rather than within volumes puts those numbers in its
# Number column, where they can be read exactly as a Whole column is read.  Returns the rows with each
# one's Number cell standing as its Whole cell.  A row whose cell the page leaves blank, but whose issue
# name ends in a number -- Sanders leaves it blank on its "Sanders 1" and the Planet on its "The Planet 1"
# -- is read as the number in the name, since otherwise the report asks for an issue the page plainly
# lists.  (A blank cell in a Whole column is a different matter: an issue may really have carried no whole
# number.)  A name ending in a number larger than any the cells themselves give is passed over, that being
# a year rather than an issue number.
def RowsNumberedByIssueNumber(rows: list[FanacOrgReaders.NumberingRow]) -> list[FanacOrgReaders.NumberingRow]:
    highest=max([num for row in rows for num in WholeNumbersIn(row.Number)], default=0)
    numbered: list[FanacOrgReaders.NumberingRow]=[]
    for row in rows:
        whole=row.Number
        if whole == "":
            m=re.search(r"(?:^|[ #])([0-9]+)$", row.IssueName.strip())
            if m is not None and int(m.groups()[0]) <= highest:
                whole=m.groups()[0]
        numbered.append(FanacOrgReaders.NumberingRow(IssueName=row.IssueName, Whole=whole, Held=row.Held))
    return numbered


# ====================================================================================
# A series with no whole numbers to go on may still be numbered by volume and issue number, the issue number
# starting again at 1 each time the volume increments.  Returns the issues missing from the start or from the
# middle of a volume, written V<vol>.<num>, along with how many issues the page does account for, or None if
# the page turns out not to be numbered that way.
def MissingVolNums(numbering: FanacOrgReaders.SeriesNumbering) -> tuple[list[str], int]|None:

    # A combined issue in the Number column ("3-4") is read as it is in the Whole column.  A blank Volume
    # cell is taken to mean the volume of the row above it, which is how these tables are written: Australian
    # SF News leaves it blank on its issue 2, between two rows which say volume 1, and counting that row as
    # having no volume at all had the report asking for an issue listed two rows further up.  Something in
    # the cell we cannot read is a different matter and ends the carry-over.
    byVol: dict[int, set[int]]={}       # Which issues of each volume we hold
    listed: dict[int, set[int]]={}      # Which ones its rows reach, whether we hold them or not
    vol=None
    for row in numbering.Rows:
        cell=WholeNumbersIn(row.Volume)
        if len(cell) == 1:
            vol=cell[0]
        elif row.Volume != "":
            vol=None
        issues=WholeNumbersIn(row.Number)
        if vol is None or len(issues) == 0:
            continue
        listed.setdefault(vol, set()).update(issues)
        if row.Held:        # A row with no file behind it is an issue we lack (see ReadWholeNumbers)
            byVol.setdefault(vol, set()).update(issues)
    held=sum(len(issues) for issues in byVol.values())
    if held < gMinIssuesToTestNumbering:
        return None

    # Taking the first issue of a volume to be number 1 is only safe where the page really does start each
    # volume again at 1.  Some number their issues straight through instead -- Fantasy Review runs V1#1-6,
    # V2#7-12, V3#13-16 -- and assuming a restart there would ask for a dozen issues which never existed.
    vols=sorted(listed)
    if len(vols) > 1 and not any(1 in listed[vol] for vol in vols[1:]):
        return None

    # Only the gaps at the start of a volume and inside it.  Where a volume ended is not something the page
    # tells us, and the volumes of one fanzine are not all the same length.
    missing: list[str]=[]
    for vol in vols:
        gaps=[num for num in range(1, max(listed[vol])+1) if num not in byVol.get(vol, set())]
        missing.extend(f"V{vol}.{run}" for run in CompressRuns(gaps))
    return missing, held


# ====================================================================================
# Work out, for each fanzine series, whether its whole numbers run in order and which of them are missing.
# Returns two lists: the series needed to complete, as (an issue of the series, the text of its report row,
# how many issues its numbering accounts for), and the series whose numbering cannot be read, as (an issue
# of the series, the text of its report row).
# The numbers come from each page's own Whole column (see FanacOrgReaders.SeriesNumbering) rather than from
# the issues' FanzineSerials, which may have had their whole numbers inferred from the issues' titles.
def AnalyzeSeriesNumbering(fanacIssueList: list[FanzineIssueInfo]) -> tuple[list[tuple[FanzineIssueInfo, str, int]], list[tuple[FanzineIssueInfo, str]]]:

    if len(FanacOrgReaders.gSeriesNumbering) == 0:
        LogError("AnalyzeSeriesNumbering: no page numbering was recorded, so both whole-number reports will be empty."
                 "  This is what happens on a run which uses the saved fanzine list instead of reading the pages.")
        return [], []

    # One representative issue per series: the reports need a FanzineIssueInfo to hang the series' name and
    # URL on, and everything else comes out of the SeriesNumbering.
    representative: dict[str, FanzineIssueInfo]={}
    for fz in fanacIssueList:
        representative.setdefault(fz.Series.DirURL, fz)

    needed: list[tuple[FanzineIssueInfo, str, int]]=[]
    annoying: list[tuple[FanzineIssueInfo, str]]=[]

    for dirURL, fz in representative.items():
        # A Collection (or a page keyworded "Alphabetize individually") is a grab-bag of unrelated issues
        # rather than a numbered run, so neither report has anything to say about it.
        if fz.Series.AlphabetizeIndividually:
            continue
        numbering=FanacOrgReaders.gSeriesNumbering.get(dirURL)
        if numbering is None or len(numbering.Rows) < gMinIssuesToTestNumbering:
            continue

        # There are three ways a series can leave us with no whole numbers to work with.  None of them is the
        # end of it: the series may be numbered by volume and issue number instead, which is tried below.
        noWholes=""                 # Why the whole numbers are no use.  Empty means they are usable.
        nums: list[int]=[]          # Where each readable Whole cell starts, in page order
        present: set[int]=set()     # Every whole number the page accounts for
        faults: list[str]=[]        # What is wrong with the way they run
        rows=numbering.Rows         # The rows the numbers are read from, Whole cell by Whole cell
        if not numbering.HasWholeColumn:
            noWholes="No Whole column"
        else:
            # A blank Whole cell is fine -- an issue between two numbered ones may simply not have carried a
            # whole number -- but a column in which every cell is blank tells us nothing.
            wholes=[row.Whole for row in numbering.Rows if row.Whole != ""]
            if len(wholes) == 0:
                noWholes="The Whole column is empty"
            else:
                # A cell we cannot read as a whole number is passed over rather than held against the series.
                # Only a column with nothing readable in it at all stops us.  (See WholeNumbersIn.)
                nums, present, faults=ReadWholeNumbers(rows)
                if len(nums) == 0:
                    noWholes=f"No whole numbers in the Whole column, only: {', '.join(wholes)}"

        if noWholes != "":
            volNums=MissingVolNums(numbering)
            if volNums is not None:
                missingVolNums, heldVolNums=volNums
                if len(missingVolNums) > 0:
                    needed.append((fz, ", ".join(missingVolNums), heldVolNums))
                continue

            # A page which numbers its issues but has no volume for them to be numbered within is numbering
            # them straight through, so its Number column is a whole-number column under another name: the
            # Planet's 1, 3, 4, 5, 6 is a run with its 2 missing.  Read it exactly as a Whole column is read,
            # faults and all.  (A page which does have volumes has already been through MissingVolNums.)
            if numbering.HasNumberColumn and not any(len(WholeNumbersIn(row.Volume)) > 0 for row in numbering.Rows):
                rows=RowsNumberedByIssueNumber(numbering.Rows)
                nums, present, faults=ReadWholeNumbers(rows)

            if len(nums) == 0:
                # Numbered neither by volume and issue nor by issue alone, so there is nothing we can say
                # about this series.  A series of individually-titled issues was never numbered at all,
                # which is not annoying, it is just not numbered: say so only when the page looks like it
                # is numbering its issues somehow.
                numberedTitles=len([1 for row in numbering.Rows if re.search(r"[0-9]$", row.IssueName.strip()) is not None])
                if noWholes != "No Whole column" or numbering.HasNumberColumn or 2*numberedTitles >= len(numbering.Rows):
                    annoying.append((fz, noWholes))
                continue

        # A second fanzine riding along on the page numbers its own issues, and those numbers read as faults
        # in the numbering of the fanzine the page is about.  Where setting aside the issues which are not
        # named for the series leaves numbering which runs in order, that is what the page means, so the
        # series is read without them: Obsessions, which carries one issue of Subsessions, is then a plain
        # run with gaps in it.  Only the rows carrying a number are weighed, since they are the only ones
        # which can be out of order.
        if len(faults) > 0:
            numbered=[row for row in rows if len(WholeNumbersIn(row.Whole)) > 0]
            named=RowsNamedForTheSeries(fz.Series.SeriesName, numbered)
            if named is not None:
                namedNums, namedPresent, namedFaults=ReadWholeNumbers(named)
                if len(namedFaults) == 0 and len(namedNums) >= gMinIssuesToTestNumbering:
                    Log(f"AnalyzeSeriesNumbering: {fz.Series.SeriesName}: setting aside the {len(numbered)-len(named)}"
                        f" numbered issue(s) not named for the series leaves numbering which runs in order ({faults})")
                    rows, nums, present, faults=named, namedNums, namedPresent, namedFaults

        if len(faults) > 0:
            annoying.append((fz, "; ".join(faults)))
            continue

        # A series is taken to have started at 1, so the numbers missing ahead of the first one we hold count
        # just as the ones inside the run do -- Phoenix holds 4, 5, 7, 8, 9 and wants 1-3 as well as 6.  Where
        # it ended is a different matter, which the page does not tell us: nothing past the highest is counted.
        # Every numbered row on the page can be one with no file behind it, in which case we hold none of
        # the issues it numbers and cannot say where the gaps in the run are.
        if len(present) == 0:
            continue

        missing=[num for num in range(1, HighestNumbered(rows)+1) if num not in present]
        if len(missing) > 0:
            needed.append((fz, ", ".join(CompressRuns(missing, "#")), len(present)))

    return needed, annoying


def SortFanacIssueListByTitle(fanacIssueListByTitle):
    fanacIssueListByTitle.sort(key=lambda elem: elem.FIS.FormatYearMonthForSorting())  # Sorts in place on order in index page, which is usually a good proxy for date

    def MessySort(x: FanzineIssueInfo):  # This handles the fact that MT Void is scattered among many pages, so position does not work for it.  Ugly.
        if "MT Void" in x.SeriesName:
            return x.FIS.FormatYearMonthForSorting()
        return f"{x.Position:0>5}"

    fanacIssueListByTitle.sort(key=MessySort)
    # Sorts in place on fanzine's Series name+Series title (added to disambiguate similarly-named fanzines
    # The leading articles must come off the series name *before* the editor is appended: RemoveArticles() has a special case which preserves
    # a name that is nothing but an article, and appending the editor first hides that name from it, leaving the editor as the whole sort key.
    # The directory is the second element of the key rather than more text on the end of the first, so that it
    # settles exact ties and nothing else: appending it to the string moved "A Fanzine for" (ed. Jack Harness)
    # past "A Fanzine for Jack Harness", whose name and editor run together into the very same text.  A tie is
    # two series giving both the same name and the same editor -- the two different fanzines called Warp, both
    # edited by "various", are such a pair -- and breaking it keeps each directory's issues together, which is
    # what lets the reports give each directory a block of its own.  Without it the two Warps' issues interleave
    # by their position on their own pages, and every row would start a block.
    fanacIssueListByTitle.sort(key=lambda elem: (FlattenTextForSorting(elem.SeriesName, RemoveLeadingArticles=True)+" "+FlattenTextForSorting(elem.SeriesEditor), elem.Series.DirURL))


# End of main()
##################################################################
##################################################################
##################################################################


# ====================================================================================
# Read fanac.org/fanzines/Classic_Fanzines.html amd /Modern_Fanzines.html
# Read the table to get a list of all the fanzines on Fanac.org
# Return a list of tuples (name on page, name of directory)
#       The name on page is the display named used in the fanzine series tables (e.g., "Classic Fanzines")
#       The name of directory is the name of the directory pointed to

def ReadAllFanacFanzineMainPages(rootDir: str, classicNames: dict[str, list[str]]) -> list[tuple[str, str]]:
    Log("----Begin reading Classic table")
    # This is a list of fanzines on Fanac.org
    # Each item is a tuple of (compressed name,  link name,  link url)
    fanacFanzineDirectoriesList: list[tuple[str, str]]=[]
    directories=ReadList(InputFilePathname(rootDir, "control-topleveldirectories.txt"))
    if len(directories) == 0:
        directories=["https://www.fanac.org/fanzines/Classic_Fanzines.html"]
    for directory in directories:
        fanacFanzineDirectoriesList.extend(ExtractTitlesFromClassicFanzinePage(directory, classicNames))

    Log("----Done reading Classic table")
    return fanacFanzineDirectoriesList


# ======================================================================
# Read one of the main fanzine directory listings and append all the fanzines directories found to the dictionary
def ExtractTitlesFromClassicFanzinePage(url: str, classicNames: dict[str, list[str]]) -> list[tuple[str, str]]:
    contents=FetchFileFromServer(url)
    if contents is None:    # The fetch failed and has already logged why.  Don't hand None to the parser.
        LogError(f"***ExtractTitlesFromClassicFanzinePage: Could not load {url}. No fanzines will be found.")
        return []
    # Extract a table of the html for all the rows in the Classic Fanzines table
    rows=ReadClassicFanzinesTable(contents)
    if rows is None:
        return []

    # Interpret the html for each row and append it to fanacFanzineDirectoriesList
    fanacFanzineDirectoriesList: list[tuple[str, str]]=[]
    for row in rows[1:]:
        cols=re.split(r"</td>(?:|\n|\\n)*<td[^>]*>", row, flags=re.IGNORECASE|re.DOTALL)
        if len(cols) < 2:   # A row which doesn't split into cells has no link for us to find.  Skip it rather than ending the run.
            LogError(f"***ExtractTitlesFromClassicFanzinePage: {url} contains a row of {len(cols)} cell(s) where at least two are needed."
                     f"  Whatever fanzine it names will be missing from every report.  The row is: {row.strip()[:200]}")
            continue
        href=cols[1]
        href=re.sub(r"</?strong>", "", href, flags=re.IGNORECASE|re.MULTILINE)      # Remove b<strong> and </strong> as they're not informative
        m=re.match(r".*?<a href=(.*?)>(.*?)</a>", href, flags=re.IGNORECASE|re.DOTALL)
        if m is None:
            Log(f"ReadModernOrClassicTable: unscannable: {cols}")
            continue
        dirname=m.groups()[0]
        dirname=html.unescape(dirname)
        # startswith()/endswith() rather than dirname[0]/dirname[-1] because an empty href would make those raise IndexError
        if dirname.startswith('"') and dirname.endswith('"'):
            dirname=dirname[1:-1]
        name=m.groups()[1]
        name=html.unescape(name)
        #name=name.replace("&gt;", ">").replace("&lt;", "<").replace("&amp;", "&").replace("&quot;", "'")
        if name.startswith("'") and name.endswith("'"):
            name=name[1:-1]
        if dirname == "":   # A nameless directory means nothing to us, and would make the skippers tests in ReadFanacFanzineIssues() raise IndexError
            LogError(f"***ExtractTitlesFromClassicFanzinePage: {url} has a row whose link has an empty directory name."
                     f"  It is skipped, so the fanzine '{name}' will be missing from every report.")
            continue
        AddFanacDirectory(fanacFanzineDirectoriesList, name, dirname, classicNames)

    return fanacFanzineDirectoriesList



def ReadFile(filename: str) -> list[str]:
    # The report header and footer control files live with the other inputs.  This is called from deep inside the
    # report writers, which have no rootDir to hand, so resolve it against the same setting main() reads.
    filename=InputFilePathname(Settings().Get("root directory", "."), filename)
    try:
        with open(filename, "r", encoding="utf-8") as f2:
            return f2.readlines()
    except:
        # If the expected control header is unavailable, bail out, otherwise return an empty list.
        LogFailureAndRaiseIfMissing(filename)
    return []


#================================================================================
# The basic notion is that a report has four levels:
#   The totality
#   The Groups -- a group of rows with a common header in the left column
#   The Rows -- one or more entries grouped together by a common thing. Each will be one of the rows under some group.
#                       All the entries collected under this row generate a single line in the right column of the report.
#   We use a bunch of lambdas to assemble the various parts. The lambdas are designated by a leading "f" followed by a UC letter
#   fSelector decides if this fanzine is to be listed and returns True for fanzines to be listed, and False for ones to be skipped. (If None, nothing will be skipped)
#   fButtonText operates on an issue and selects the character (or whatever) that will be used for button grouping
#   fGroupText and fRowText are functions which pull information out of a fanzineIssue from fanzineIssueList
#   fGroupText is the item used to decide when to start a new subsection
#   fRowText is what is listed in the subsection
def WriteHTMLTable(
                filename: str,   # Filename of report to be generated. Must be supplied

                fanacIssueList: list[FanzineIssueInfo],  # The already-sorted input list. Most be supplied
                fSelector: Callable[[FanzineIssueInfo], bool]|None = None,    # If present, selects fanzines to be included in report.  Default for None is to include all.
                #
                fGroupURL: Callable[[FanzineIssueInfo], str]|None=None,    # Function to supply the URL for the header text if one is wanted
                fBodyURL: Callable[[FanzineIssueInfo], str]|None=lambda fz: fz.URL, # Required: Function to supply the URL for the specific item
                fButtonText: Callable[[FanzineIssueInfo], str]|None = None,  # Function to supply the button text
                # A set of individual items (appearing in the right column) are collected under a header in the left column
                fGroupText: Callable[[FanzineIssueInfo], str]|None = None,  # Required: Function to supply the text which appears in the left column of each group.
                fGroupAnnot: Callable[[FanzineIssueInfo], str]|None = None,    # Function to supply annotation to the header text/link
                fRowHeaderSelect: Callable[[FanzineIssueInfo], str]|None = None,  # Function to supply an individual items text to be used to decide its header
                fCompareRowHeaderText: Callable[[str, str], bool]|None = None,  # If present, is used to determine two header texts to see if they are different.
                includeRowHeaderCounts: bool = True,  # Include counts in header block!
                #
                fRowText: Callable[[FanzineIssueInfo], str]|None = None,  # Required: Function to supply the row's body text
                fRowAnnot: Callable[[FanzineIssueInfo], str]|None = None,  # Function to supply annotation to the rows
                fCompareRowBodyText: Callable[[str, str], bool]|None = None,    # If present, is used to compare two fRowBodyGroupBy()s to see if they are identical
                fRowBodyGroupBy: Callable[[FanzineIssueInfo], str]|None = None,   # If present, generates the text to compare body rows so that duplicates can be skipped
                #
                topCountText: str = "",
                reportFilename: str = "",
                inAlphaOrder: bool = False,
                showDuplicateBodyRows: bool=True,
                # Let the browser skip laying out rows which are off screen.  A report like the alphabetical listing is
                # a million pixels tall and the browser lays all of it out before showing anything; switching this on
                # took a full relayout there from 41.5ms to 0.9ms and a scroll to the middle and back from 121.6ms to
                # 4.7ms.  It changes nothing a reader sees -- find-in-page and the jump anchors both still reach a
                # skipped row, printing to PDF is unaffected, and the two versions were indistinguishable on screen.
                # Worth switching on for any of the big reports; Series_by_Country is not one, having only 43 rows.
                skipOffscreenRows: bool=False,
                # Alternate titles to merge into the listing as "see <the name it is filed under>" rows.
                # Each is (sort key, alternate name, canonical name, URL); the list must already be sorted.
                crossReferences: list[tuple[str, str, str, str]]|None=None,

                debugflag=False)\
                -> None:

    if fCompareRowHeaderText is None:
        fCompareRowHeaderText=lambda f1, f2: f1.casefold() == f2.casefold()
    if fCompareRowBodyText is None:
        fCompareRowBodyText=lambda f1, f2: f1.casefold() == f2.casefold()
    if fGroupText is None:
        LogError(f"WriteTable: critical parameter 'fGroupText' is None in call to generate {filename}")
        return
    if fRowHeaderSelect is None:  # The default is for the header selection rule to be the same as the header; but sometimes this is not the case
        fRowHeaderSelect=fGroupText  # Note that this may also be None
    if fRowText is None:
        LogError(f"WriteTable: critical parameter 'fRowBodyText' is None in call to generate {filename}")
        return
    if fBodyURL is None:
        LogError(f"WriteTable: critical parameter 'fURL' is None in call to generate {filename}")
        return
    if (not showDuplicateBodyRows) and fRowBodyGroupBy is None:
        LogError(f"WriteTable: showDuplicateBodyRows is False, yet fRowBodySelect is None in call to generate {filename}")
        return


    #--------------------------
    #....... Header .......
    # HTML needs to include a header.
    # It will be a combination of the contents of "control-Header (basic).html" with headerInfoFilename
    basicHeadertext=ReadFile("control-Header (basic).html")
    if not basicHeadertext:
        LogError(f"WriteTable: critical parameter basicHeadertext is None in call to generate {filename}")
        return

    # Read the specialized control.html file for this type of report
    specialText=ReadFile(reportFilename)
    if specialText:
        specialText=[s for s in specialText if len(s) > 0 and s[0] !="#"]   # Ignore comments
        title=specialText[0]
        del specialText[0]

        # Do the substitutions
        for i in range(0, len(basicHeadertext)):
            if basicHeadertext[i].strip() == "<title>title</title>":
                basicHeadertext[i]=f"<title>{title}</title>"
            if basicHeadertext[i].strip() == "<h1>title</h1>":
                basicHeadertext[i]=f"<h1>{title}</h1>"
        basicHeadertext.extend(specialText)

    # Initialize the output variable which will eventually be written to the file
    output="\n".join(basicHeadertext)

    if skipOffscreenRows:
        # contain-intrinsic-size is the height the browser assumes for a row it has not laid out.  Each row below
        # carries its own estimate; this is the fallback for anything which does not.  229px is the measured mean.
        output=output.replace("</head>",
                              '    <style>\n'
                              '      .row.border { content-visibility: auto; contain-intrinsic-size: auto 229px; }\n'
                              '    </style>\n</head>', 1)

    # Externally supplied summary count text
    if topCountText:
        topCountText=topCountText.replace("\n", "<p>")
        topCountText=f"<p>{topCountText}</p>\n"
        output+=topCountText

    #--------------------------
    # -- Jump buttons --
    # If we have an HTML header, we need to create a set of jump buttons.
    # If it's alpha, the buttons are by 1st letter; if date it's by decade
    # First, we determine the potential button names.  There are two choices: Letters of the alphabet or decades

    headers=set()
    for fz in fanacIssueList:
        if fSelector is None or fSelector(fz):
            if fButtonText is not None:
                if fButtonText(fz) is not None:
                    headers.add(fButtonText(fz))


    headerlist=list(headers)
    headerlist.sort(key=lambda elem: elem.lower())
    buttonlist=""
    for item in headerlist:
        if buttonlist:
            buttonlist=buttonlist+" &mdash; "
        buttonlist+=FormatLink("#"+ item, item)

    # Write out the button bar
    output+=f"{buttonlist}<p><p>\n"

    #--------------------------
    #....... Main table .......
    # Start the table if this is HTML
    # The structure is
    #   <div class="row border">        # This starts a new bordered box (a fanzine, a month)
    #       <div class=col_md_2> (1st col: box title) </div>
    #       <div class=col_md_10> (2nd col, a list of fanzine issues)
    #           <a>issue</a> <br>
    #           <a>issue</a> <br>
    #           <a>issue</a> <br>
    #       </div>
    #   </div>

    output+='<div>\n'  # Begin the main table

    lastRowHeaderSelect: str=""
    lastRowBodySelect: str=""
    buttonLettersSeen: set[str]=set()   # The jump-button letters (or decades) which already have an anchor
    crossRefIndex: int=0                # How far through crossReferences we have got

    def CrossReferenceRows(upTo: str) -> str:
        # Emit every cross-reference which sorts at or before upTo.  They carry no issues of their own: the left
        # column is the name the reader looked up, the right column points at the fanzine it is filed under.
        nonlocal crossRefIndex
        block=""
        while crossReferences is not None and crossRefIndex < len(crossReferences) and crossReferences[crossRefIndex][0] <= upTo:
            _, altName, canonical, dirUrl=crossReferences[crossRefIndex]
            # Not run through UnicodeToHtml2() here: the whole of output is passed through it once at the end.
            # A cross-reference is always a single line, so its height estimate is the one-issue case.
            xrefStyle=' style="contain-intrinsic-size:auto 73px"' if skipOffscreenRows else ""
            block+=f'<div class="row border"{xrefStyle}>\n'
            block+=f'  <div class="col-md-3">{altName}</div>\n'
            block+=f'    <div class=col-md-9>see {FormatLink(dirUrl, canonical)}</div>\n'
            block+='</div>\n'
            crossRefIndex+=1
        return block

    # We walk fanacIssueList by index so we can run a sub-loop for the secondary boxes in the 2nd column.
    for i in range(len(fanacIssueList)):
        fz=fanacIssueList[i]

        # Do we skip this fanzine completely?
        if fSelector is not None and not fSelector(fz):
            continue
        # No caller's fBodyURL currently returns None -- the default returns FanzineIssueInfo.URL, which is always a
        # string (it yields "<no url>" when there is no filename), and the two which supply their own return a
        # Series.DirURL, never None over the whole of fanac.org.  The guard stays because fBodyURL is supplied by the
        # caller: one which could return None would otherwise put href="None" into the report.
        if fBodyURL is not None and fBodyURL(fz) is None:
            continue

        # Start a new main row
        # Deal with Column 1

        # We start a new main row when fCompareRowHeaderText() thinks that fRowHeaderSelect() has changed
        # Note that they have defaults, so they do not need to be checked for None
        if not fCompareRowHeaderText(lastRowHeaderSelect, fRowHeaderSelect(fz)):
            if lastRowHeaderSelect != "":  # If this is not the first sub-box, we must end the previous sub-box by ending its col 2
                output+='    </div></div>\n'

            if includeRowHeaderCounts:
                # Count the issues in this block.
                fc=CountSublist(fCompare=fCompareRowHeaderText, fRowSelect=fRowHeaderSelect, fSelector=fSelector, fanacIssueList=fanacIssueList[i:], CountTitles=True)

            # Since this is a new main row, we write the row header in col 1
            # Col 1 will contain just one cell while col2 may -- and usually will -- have multiple.

            # Any alternate titles which sort before this heading go in ahead of it.  This is done before the jump
            # anchor below so that a letter's anchor stays on a real fanzine rather than landing on a cross-reference.
            # fGroupText, not fRowHeaderSelect: the latter concatenates the editor onto the name, while the report is
            # sorted on the name first.  Comparing against the concatenation would misplace cross-references.
            output+=CrossReferenceRows(FlattenTextForSorting(fGroupText(fz), RemoveLeadingArticles=True).replace(" ", ""))

            # Get the button link string, and check if we have a new decade (or 1st letter) and need to create a new jump anchor
            buttonLinkString: str=""
            if fButtonText is not None:
                if fButtonText(fz) is not None:
                    buttonLinkString=fButtonText(fz)
            # Each letter gets its anchor once.  Comparing against the previous row instead would plant a second
            # anchor of the same name wherever the sort order and the button letter disagree, and a browser jumps to
            # the first of them -- which is how the "T" button once landed on a fanzine filed among the numbers.
            # A report with no fButtonText has no jump buttons and so wants no anchors: buttonLinkString stays "".
            if buttonLinkString != "" and buttonLinkString not in buttonLettersSeen:
                output+=f'<a name="{buttonLinkString}"></a>'
                buttonLettersSeen.add(buttonLinkString)

            # A row's height is very close to 47px of heading and padding plus 26px per issue -- fitted against every
            # row of the real report, that predicted its 1,027,334px total to within 1%.  Telling the browser this
            # per row is what keeps the scrollbar honest while the rows themselves are still unlaid-out.
            rowStyle=""
            if skipOffscreenRows and includeRowHeaderCounts:
                rowStyle=f' style="contain-intrinsic-size:auto {47+26*max(fc.Issuecount, 1)}px"'
            output+=f'<div class="row border"{rowStyle}>\n'  # Start a new sub-box
            # Write the 1st column header for a bunch of 2nd column fz's
            # We sometimes have a very long single word in a fanzine name which does not wrap, but which collides with the second column.
            # Detect it and, if necessary, add a wrap to the HTML
            wrapper=""
            if max([len(x) for x in fGroupText(fz).split(" ")]) > 20:
                wrapper=" text-break"
            output+=f'  <div class="col-md-3{wrapper}">'
            if fGroupURL is not None:
                if inAlphaOrder:
                    output+=FormatLink(fGroupURL(fz), fGroupText(fz))
                else:
                    output+=fGroupText(fz)
                if fGroupAnnot is not None:
                    output+=fGroupAnnot(fz)
            else:
                output+=fGroupText(fz)

            if includeRowHeaderCounts:
                output+=f"<br><small>{fc}</small>"

            output+='</div>\n'
            output+='    <div class=col-md-9>\n' # Start col 2

        # We sometimes print only the 1st row of column 2 of a block, skipping the rest.
        # These are treated as two separate cases
        # Deal with Column 2
        if showDuplicateBodyRows:
            # The hyperlink goes in column 2, in this case a link to the specific fanzine
            # There are two kinds of hyperlink: Those with just a filename (xyz.html) and those with a full URL (http://xxx.vvv.zzz.html)
            # The former are easy, but the latter need to be processed
            bodytext=fRowText(fz)
            if fBodyURL is not None:
                # if there is a pipe character in the string, we only link the part before the pipe and delete the pipe
                splitext=bodytext.split("|", 2)
                if len(splitext) == 2:
                    bodytext=splitext[0]
                link=fBodyURL(fz)
                output+='        '+FormatLink(link, bodytext)

            fc=None

            annot=""
            if fRowAnnot is not None:
                annot=fRowAnnot(fz)
                if annot is not None:
                    annot=annot.strip()
            if fc is not None:
                if annot != "":
                    annot+="&nbsp;&nbsp;&nbsp;&nbsp;"
                annot+=str(fc)
            if annot != "":
                output+=Smallify(f"&nbsp;&nbsp;&nbsp;({annot})")

            output+='<br>\n'
        else:
            # We're NOT showing duplicate body rows
            # The hyperlink goes in column 2 and is a hyperlink to the *series* since there is only one row for the whole series
            # There are two kinds of hyperlink: Those with just a filename (xyz.html) and those with a full URL (http://xxx.vvv.zzz.html)
            # The former are easy, but the latter need to be processed
            if not fCompareRowBodyText(lastRowBodySelect, fRowBodyGroupBy(fz)):
                bodytext=fRowText(fz)
                if fBodyURL is not None:

                    link=fBodyURL(fz)
                    if fz.Series.AlphabetizeIndividually:
                        link=fz.URL
                    # if there is a pipe character in the string, we only link the part before the pipe and delete the pipe
                    splitext=bodytext.split("|", 2)
                    if len(splitext) == 2:
                        bodytext=splitext[0]
                    output+='        '+FormatLink(link, bodytext)

                fc=CountSublist(fCompare=fCompareRowBodyText, fRowSelect=fRowBodyGroupBy, fanacIssueList=fanacIssueList[i:])

                annot=""
                if fRowAnnot is not None:
                    annot=fRowAnnot(fz)
                    if annot is not None:
                        annot=annot.strip()
                if fc is not None:
                    if annot != "":
                        annot+="&nbsp;&nbsp;&nbsp;"
                    annot+=str(fc)
                if annot != "":
                    output+=Smallify(f"&nbsp;&nbsp;&nbsp;({annot})")

                output+='<br>\n'
                lastRowBodySelect=fRowBodyGroupBy(fz)

        if fRowHeaderSelect is not None:
            lastRowHeaderSelect=fRowHeaderSelect(fz)

    #....... Cleanup .......
    # Close the last fanzine's block before flushing, or the leftovers land inside its second column
    output+='</div>\n</div>\n'
    output+=CrossReferenceRows("￿")   # Any alternate titles which sort after the last fanzine
    output+="\n".join(ReadFile("control-Default.Footer"))

    # The file being created.
    output=UnicodeToHtml2(output)
    with open(filename, "w+", encoding="utf-8") as f:
        f.write(output)


def CountSublist(fCompare: Callable[[str, str], bool], fRowSelect: Callable[[FanzineIssueInfo], str], fSelector: Callable[[FanzineIssueInfo], str]|None=None, fanacIssueList: list[FanzineIssueInfo]|None=None, CountTitles: bool=False) -> FanzineCounts:
    fc=FanzineCounts()
    tempLastRowHeaderSelect=fRowSelect(fanacIssueList[0])
    for fz in fanacIssueList:  # Loop through fanacIssueList starting at the current position which is the start of a block.
        if fSelector is not None and not fSelector(fz):
            continue
        if not fCompare(tempLastRowHeaderSelect, fRowSelect(fz)):
            break  # Bail when the block selection changes
        fc+=fz
        if CountTitles:
            fc+=fz.SeriesName
    return fc


#================================================================================
# fGroupText and fRowText and fSelector are all lambdas
#   fSelector decides if this fanzine is to be listed and returns True for fanzines to be listed, and False for ones to be skipped. (If None, nothing will be skipped)
#   fButtonText operates on an issue and selects the character (or whatever) that will be used for button grouping
#   fGroupText and fRowText are functions which pull information out of a fanzineIssue from fanzineIssueList
#   fGroupText is the item used to decide when to start a new subsection
#   fRowText is what is listed in the subsection
def WriteTxtTable(filename: str,
               fanacIssueList: list,  # The sorted input list
               fRowText: Callable[[FanzineIssueInfo], str],  # Function to supply the row's body text
               fGroupText: Callable[[FanzineIssueInfo], str]|None = None,  # Function to supply the header text
               fRowHeaderSelect: Callable[[FanzineIssueInfo], str]|None = None,  # Function to supply the header text to be used to separate headers. (Needed to disambiguate fanzines series with the same title
               fGroupAnnot: Callable[[FanzineIssueInfo], str]|None = None,  # Function to supply annotation to the headers
               fCompareRowHeaderText: Callable[[str, str], bool]|None = None,        # If present, is used to determine if the row header text has changed
               topCountText: str= "",
               fSelector: Callable[[FanzineIssueInfo], bool]|None = None,
               # Alternate titles to merge into the listing, exactly as WriteHTMLTable does.
               # Each is (sort key, alternate name, canonical name, URL); the list must already be sorted.
               crossReferences: list[tuple[str, str, str, str]]|None=None)\
                -> None:
    Log(f"WriteTxtTable({filename} called")
    if fCompareRowHeaderText is None:
        fCompareRowHeaderText=lambda f1, f2: f1 == f2
    if fRowHeaderSelect is None:  # The default is for the header selection rule to be the same as the header; but sometimes this is not the case
        fRowHeaderSelect=fGroupText     # Note that this may also be None

    with open(filename, "w+", encoding="utf-8") as f:

        #....... Header .......
        if topCountText:
            f.write(topCountText)

        lastRowHeaderSelect: str=""
        crossRefIndex: int=0                # How far through crossReferences we have got

        def CrossReferenceBlocks(upTo: str) -> str:
            # Every cross-reference sorting at or before upTo, in the same shape as a fanzine: the name the reader
            # looked up on its own line, then an indented line pointing at the fanzine it is filed under.
            nonlocal crossRefIndex
            block=""
            while crossReferences is not None and crossRefIndex < len(crossReferences) and crossReferences[crossRefIndex][0] <= upTo:
                _, altName, canonical, _=crossReferences[crossRefIndex]
                block+="\n"+altName+"\n   see "+canonical+"\n"
                crossRefIndex+=1
            return block

        # We walk fanacIssueList by index so we can run a sub-loop for the secondary boxes in the 2nd column.
        for fz in fanacIssueList:
            # Do we skip this fanzine?
            if fSelector is not None and not fSelector(fz):
                continue

            # Start a new main row?
            # Deal with Column 1
            if fGroupText is not None:
                # We start a new main row when fCompareRowHeaderText() thinks that fRowHeaderSelect() has changed
                # Note that they have defaults, so they do not need to be checked for None
                if not fCompareRowHeaderText(lastRowHeaderSelect, fRowHeaderSelect(fz)):
                    lastRowHeaderSelect=fRowHeaderSelect(fz)

                    f.write(CrossReferenceBlocks(FlattenTextForSorting(fGroupText(fz), RemoveLeadingArticles=True).replace(" ", "")))
                    f.write("\n"+fGroupText(fz))
                    if fGroupAnnot is not None and fGroupAnnot(fz) is not None:
                        f.write("    "+RemoveAllHTMLTags2(fGroupAnnot(fz)))
                    f.write("\n")

            # Deal with "Column 2" (the indented stuff)
            bodytext=fRowText(fz)
            bodytext=bodytext.replace("|", "", 1)  # Ignore the first  embedded "|" character
            f.write("   "+bodytext+"\n")

        f.write(CrossReferenceBlocks("￿"))   # Any alternate titles which sort after the last fanzine
    Log(f"WriteTxtTable({filename} completed")


# -------------------------------------------------------------------------
# The tags report: each tag with the fanzine index pages carrying it, and then the tags in the master list which
# no page uses.
# A page's tags are read by FanacOrgReaders as it reads the page, so a run from the saved fanzine list has none
# of them.  The master list is FanzinesEditor's: a comma-separated file at the root of the site being analyzed
# (see FanzinesEditor/MasterTags.py).  Tags are matched ignoring case, as FanzinesEditor matches them.
def WriteTagsReport(filename: str, timestamp: str) -> None:

    # Gather the pages under their tags.  Two pages may spell one tag differently, so a tag is gathered under its
    # folded form and shown as the master list spells it -- or, failing that, as the first page using it does.
    pagesByTag: dict[str, list[tuple[str, str]]]={}     # Folded tag -> (the page's name, its directory URL)
    spelling: dict[str, str]={}                         # Folded tag -> the spelling to show it in
    for url, page in FanacOrgReaders.gSeriesTags.items():
        for tag in page.Tags:
            pagesByTag.setdefault(tag.casefold(), []).append((page.PageName, url))
            spelling.setdefault(tag.casefold(), tag)

    # The master list the pages are supposed to choose their tags from.  fanac.org answers a request for a file
    # which is not there with a 404 page rather than a failure, and FetchFileFromServer hands back whatever came,
    # so anything with markup in it means there is no list to read.
    masterFilename="Master Tags List.txt"       # FanzinesEditor's MasterTags.Filename
    rootUrl="https://"+Settings().Get("Website URL", default="")
    master=FetchFileFromServer(rootUrl+"/"+urllib.parse.quote(masterFilename))
    masterTags: list[str]|None=None
    if master is not None and "<" not in master:
        masterTags=[x.strip() for x in master.split(",") if x.strip() != ""]
        for tag in masterTags:
            spelling[tag.casefold()]=tag        # Where the master list has a tag, its spelling is the one to show

    with open(filename, "w+", encoding="utf-8") as f:
        print(timestamp, file=f)
        print(f"\n{Pluralize(len(pagesByTag), 'tag')} on {Pluralize(len(FanacOrgReaders.gSeriesTags), 'fanzine index page')}", file=f)

        # The tags in alphabetical order, as FanzineEditor orders the master list, and under each the pages in the
        # alphabetical order the listings use
        for folded in sorted(pagesByTag, key=lambda x: spelling[x].casefold()):
            pages=sorted(pagesByTag[folded], key=lambda x: (FlattenTextForSorting(x[0], RemoveLeadingArticles=True), x[1]))
            print(f"\n{spelling[folded]}   ({Pluralize(len(pages), 'page')})", file=f)
            for name, url in pages:
                print(f"   {name:<50} {url}", file=f)

        if masterTags is None:
            print(f"\n\nThere is no {masterFilename} at {rootUrl} to compare these with.", file=f)
        else:
            unused=[tag for tag in masterTags if tag.casefold() not in pagesByTag]
            print(f"\n\nThe master list holds {Pluralize(len(masterTags), 'tag')}.", file=f)
            if len(unused) == 0:
                print("Every tag in it is on some page.", file=f)
            else:
                print(f"{Pluralize(len(unused), 'tag')} in it {'is' if len(unused) == 1 else 'are'} on no page:", file=f)
                for tag in sorted(unused, key=lambda x: x.casefold()):
                    print(f"   {tag}", file=f)



# -------------------------------------------------------------------------
# We have a name and a dirname from the fanac.org Classic and Modern pages.
# The dirname *might* be a URL in which case it needs to be handled as a foreign directory reference
# -------------------------------------------------------------------------
# A fanzine which changed its name is indexed under only one of them, so a reader looking up the other finds nothing.
# (Someone looking for "Starship" gets no heading: its issues are filed under "Algol".)  Build a list of the alternate
# names worth a cross-reference in the alphabetical report.
#
# classicNames holds every name the Classic page gives a directory; headerNamed holds the directories whose series name
# came from the page's own <!--name--> comment.
# Returns (sort key, the alternate name, the name it is filed under, that fanzine's URL), sorted ready to merge
# into the alphabetical report.
def BuildAlternateTitleCrossReferences(rootDir: str, fanacIssueList: list[FanzineIssueInfo], classicNames: dict[str, list[str]], headerNamed: set[str]) -> list[tuple[str, str, str, str]]:

    def Flatten(s: str) -> str:
        return FlattenTextForSorting(s, RemoveLeadingArticles=True).replace(" ", "")

    def Names(s: str) -> set[str]:
        # A series name may pack several names together: "Aussiecon Flyer, Offspring of Aussiecon Flyer"
        return {Flatten(x) for x in re.split(r"\s*[,/]\s*", s)+[s] if len(x.strip()) > 0}-{""}

    # What the report actually shows, keyed by directory.  A series which alphabetizes individually is a Collection
    # page -- One Shots, References -- where each issue is its own heading and an alternate name means nothing.
    displayed: dict[str, str]={}
    collections: set[str]=set()
    everyNameShown: set[str]=set()
    for fz in fanacIssueList:
        dirUrl=fz.Series.DirURL.rstrip("/")
        everyNameShown|=Names(fz.Series.SeriesName)   # Every heading in the report, a Collection's issue headings included
        if fz.Series.AlphabetizeIndividually:
            collections.add(dirUrl)
        else:
            displayed[dirUrl]=fz.Series.SeriesName

    # A few Collection pages are not tagged as such and so are not in collections above: their <!--name--> names one
    # item inside them ("2010s One Shots" is headed "Neither Complete Nor Conclusive").  Cross-referencing those would
    # point a reader at one arbitrary item, so the names are listed in a control file until the pages are corrected.
    noCrossReference={FlattenTextForSorting(x, RemoveLeadingArticles=True) for x in
                      ReadList(InputFilePathname(rootDir, "control-NoCrossReference.txt"))}

    crossReferences: list[tuple[str, str, str, str]]=[]
    for dirname, names in classicNames.items():
        dirUrl=urllib.parse.urljoin("https://fanac.org/fanzines/", dirname).rstrip("/")
        if dirUrl in collections or dirUrl not in displayed or dirUrl not in headerNamed:
            continue
        canonical=displayed[dirUrl]
        for name in names:
            key=Flatten(name)
            if key == "" or key in Names(canonical) or key in everyNameShown:
                continue    # It is the name already shown here, or it is a fanzine in its own right elsewhere
            if FlattenTextForSorting(name, RemoveLeadingArticles=True) in noCrossReference:
                continue
            # Names which are near-identical are a misspelling on one side or the other, not an alternate title.
            # Those belong in the Classic-vs-report comparison for someone to fix on the page, not in this report.
            if SequenceMatcher(None, key, Flatten(canonical)).ratio() >= 0.85:
                continue
            crossReferences.append((key, name, canonical, dirUrl))

    crossReferences.sort()
    Log(f"BuildAlternateTitleCrossReferences: {len(crossReferences)} alternate titles will be cross-referenced")
    return crossReferences


# -------------------------------------------------------------------------
def AddFanacDirectory(fanacFanzineDirectoriesList: list[tuple[str, str]], name: str, dirname: str, classicNames: dict[str, list[str]]) -> None:

    # The Classic page routinely lists one directory under several names: SF_Review appears there as Alien Critic,
    # Psychotic, Richard E. Geis and Science Fiction Review.  Only one of them can be this directory's entry, but the
    # others are the fanzine's alternate titles, which the alphabetical report cross-references.  So record them all
    # before the duplicate check throws them away.
    classicNames.setdefault(dirname, []).append(name)

    # We don't want to add duplicates. A duplicate is one which has the same dirname, even if the text pointing to it is different.
    dups=[e2 for e1, e2 in fanacFanzineDirectoriesList if e2 == dirname]
    if dups:
        Log(f"   AddFanacDirectory: another name for {dirname}: {name}")
        return

    if dirname.startswith("http"):
        LogError(f"    AddFanacDirectory: ignored, because is HTML: {dirname}")
        return

    # Add name and directory reference
    Log(f"   AddFanacDirectory: added to fanacFanzineDirectories:  {name=}  {dirname=}")
    fanacFanzineDirectoriesList.append((name, dirname))
    return


# -------------------------------------------------------------------------
# Compute the button text and URL for an alphabetic fanzine issue -- used in calls to WriteTable
def AlphaButtonText(fz: FanzineIssueInfo) -> str:
    # Note that this must use the same flattening as the sort in SortFanacIssueListByTitle(), or the jump anchors will land in the wrong place
    c=FlattenTextForSorting(fz.SeriesName, RemoveLeadingArticles=True)[0]
    if c == " " or c.isdigit():
        return "*"
    return c.upper()

# -------------------------------------------------------------------------
# A line of small type under a heading in the alphabetical listing: the editors, or a clubzine's club.  Both are
# often too long for the narrow left column, and the box is what lets the lines such a line wraps onto close up:
# the line spacing of a bare <small> is set by the column it sits in rather than by the <small>, so setting
# line-height on it would do nothing at all.  A box of its own gives those lines their own spacing and leaves
# the lines above and below it exactly as they were.
def AnnotateSmallLine(text: str) -> str:
    return f'<br><span style="display:inline-block; line-height:0.825"><small>{text}</small></span>'

# -------------------------------------------------------------------------
# The club behind a clubzine, for the line below the editor in the alphabetical listing.  Only a V2 index page
# names its club, and FanacOrgReaders picks the name up while it reads the page, so a run from the saved fanzine
# list has none of them.  (See FanacOrgReaders.gSeriesClubs.)
def AnnotateClub(fz: FanzineIssueInfo) -> str:
    club=FanacOrgReaders.gSeriesClubs.get(fz.Series.DirURL, "")
    if club == "":
        return ""
    return AnnotateSmallLine(club)

# -------------------------------------------------------------------------
# Compute a properly formatted date annotation -- used in calls to WriteTable
def AnnotateDate(fz: FanzineIssueInfo) -> str:
    if type(fz) is not FanzineIssueInfo:
        LogError(f"***AnnotateDate was handed a {type(fz).__name__} instead of a FanzineIssueInfo ({fz})."
                 f"  That row's date annotation will be left blank.")
        return ""
    if fz.FIS is None:
        return ""
    if fz.FIS.FD.IsEmpty():
        return ""
    return str(fz.FIS.FD.LongDates).strip()

# -------------------------------------------------------------------------
# Take a string which is lower case and turn it to City, State, US sort of capitalization -- used in calls to WriteTable
def CapIt(s: str) -> str:
    if len(s) == 0:
        return s
    if len(s) == 2:
        return s.upper()
    ret=""
    splits=s.split()
    for split in splits:
        if ret:
            ret+=" "
        ret+=split[0].upper()+split[1:]
    return ret


#----------------------------------------
# Surround the contents by <small>...</small> if it is non-empty
def Smallify(s1: str, s2: str="") -> str:
    if s1 == "":
        return ""
    if s2 == "":
        return f"<small>{s1}</small>"

    return f"<small>{s1}&nbsp;&nbsp;&nbsp;{s2}</small>"

#.........................................................
# Compute the button text and links for chronological listings -- used in calls to WriteTable
def ChronButtonText(fz: FanzineIssueInfo) -> str:
    if fz.FIS is None or fz.FIS.Year is None:
        return " "
    return str(fz.FIS.Year)[0:3]+"0s"


# ------------------------------------------------------------------------------------------------
# Live log window, the same arrangement FancyDownloader uses.  RunWithLogWindow() runs the work function in a
# background (daemon) thread while a scrollable, minimizable window shows everything it prints.  The Cancel button
# aborts the run; when the work finishes the window comes to the front and the button becomes Close.
#
# This replaces the bare console window a --console build used to put up: a black rectangle with no scrollback worth
# the name, no way to stop the run, and no icon of its own in the taskbar.
class _StdoutTee:
    # Writes to the original stream, if there is one, AND queues the text for the log window.
    def __init__(self, original, q: queue.Queue):
        self.original=original
        self.queue=q
    def write(self, text: str):
        if self.original is not None:
            try:
                self.original.write(text)
            except Exception:
                pass
        self.queue.put(text)
    def flush(self):
        if self.original is not None:
            try:
                self.original.flush()
            except Exception:
                pass


# .........................................................
# The icon, whether we are running from source or from a one-file build, which unpacks itself into a temporary
# directory and tells us where in sys._MEIPASS.
def IconPathname() -> str:
    return os.path.join(getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__))), "FanacAnalyzer.ico")


# .........................................................
def RunWithLogWindow(work) -> None:
    q: queue.Queue=queue.Queue()
    sys.stdout=_StdoutTee(sys.stdout, q)
    sys.stderr=_StdoutTee(sys.stderr, q)

    root=tk.Tk()
    root.title("FanacAnalyzer")
    root.geometry("900x600")
    # Gives the window -- and so the taskbar button -- the program's own icon.  A missing or unreadable icon is not
    # worth failing the run over, so it is only attempted.
    try:
        root.iconbitmap(IconPathname())
    except Exception:
        pass

    done=threading.Event()

    def close():
        if done.is_set():
            root.destroy()      # work already finished -- exit cleanly
        else:
            os._exit(1)         # still running -- hard-abort the whole app (the worker is a daemon thread)
    button=tk.Button(root, text="Cancel", command=close, width=12)
    button.pack(side="bottom", pady=4)
    root.protocol("WM_DELETE_WINDOW", close)

    box=scrolledtext.ScrolledText(root, wrap="word", font=("Consolas", 9))
    box.pack(side="top", fill="both", expand=True)
    box.configure(state="disabled")

    def poll():
        # Drain queued output into the widget (on the Tk main thread); auto-scroll only if already at the bottom.
        chunks=[]
        try:
            while True:
                chunks.append(q.get_nowait())
        except queue.Empty:
            pass
        if chunks:
            atBottom=box.yview()[1] >= 0.999
            box.configure(state="normal")
            box.insert("end", "".join(chunks))
            box.configure(state="disabled")
            if atBottom:
                box.see("end")
        if done.is_set() and q.empty():
            # Finished: bring the window to the front and switch Cancel -> Close.
            button.config(text="Close")
            root.title("FanacAnalyzer -- finished")
            root.deiconify()
            root.lift()
            root.attributes("-topmost", True)
            root.after(700, lambda: root.attributes("-topmost", False))
            return          # stop polling
        root.after(100, poll)

    def worker():
        try:
            work()
        except Exception:
            import traceback
            traceback.print_exc()   # captured by the tee, so it lands in the window
        finally:
            done.set()

    threading.Thread(target=worker, daemon=True).start()
    root.after(100, poll)
    root.mainloop()


#######################################
#######################################
# Run main()
if __name__ == "__main__":
    RunWithLogWindow(main)