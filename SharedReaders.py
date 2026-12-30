from typing import Self, Union

import re
import os
from contextlib import suppress
import requests
import time

import urllib.parse

from Log import Log, LogError
from FanzineIssueSpecPackage import FanzineIssueInfo, FanzineIssueSpec, FanzineDate, FanzineSerial

from HelpersPackage import CanonicizeColumnHeaders, FindHrefInString, HtmlToUnicode2
from HelpersPackage import Int0, InterpretNumber, InterpretInteger
from Settings import Settings


# =============================================================================
# The read-only inputs -- control files, report header templates, the APA templates and the <apa>-bumpf.txt files --
# live together in Input Directory, a subdirectory of Root Directory, so that several of these site-maintenance
# programs can share one working directory without their control files colliding.
# A file which is not there is looked for in Root Directory itself, so an older flat layout still works unchanged.
def InputFilePathname(rootDir: str, filename: str) -> str:
    pathname=os.path.join(rootDir, Settings().Get("Input Directory", "FanacAnalyzer - Inputs"), filename)
    if os.path.exists(pathname):
        return pathname
    return os.path.join(rootDir, filename)


class TextAndHref:
    # It accepts three initialization calls:
    #   TextAnHref(str)  -->   Attempt to turn it into text+href; if this fails it's just text
    #   TextAndHref(TextAndHref)  -- >  just make a copy
    #   TextAndHref(text, href)  -->  just assemble the arguments into a TextAndHref
    #   When only a text is supplied, and it contains more than one http link, we strip the HTML leaving just the text
    def __init__(self, text: str|Self="", href: str|None=None):
        self.Url: str=""
        self.Text: str=""

        # If an href is supplied, then just use it and whatever's in the text to populate the new TextAndHref
        if href is not None:
            # Both arguments were supplied
            self.Text=text.strip()
            self.Url=href
            return

        # OK. No href is supplied, so try to interpret the contents of the text.
        # If we are supplied with a TextAndHref, just make a copy of it
        if isinstance(text, TextAndHref):
            self.Url=text.Url
            self.Text=text.Text.strip()
            return

        # Do we have more than one link in the cell? (This probably only happens in the Mailing column with links to two or more apas.
        if text.count("href") > 1:
            # Strip the HTML
            text=re.sub(r"<a .*?>", "", text, re.IGNORECASE | re.DOTALL)
            text=re.sub(r"</a>", "", text, re.IGNORECASE | re.DOTALL)
            self.Text=text.strip()
            return

        # No, if it's a single link. Convert it to a TextAndHref
        _, self.Url, self.Text, _=FindHrefInString(text)
        if self.Url != "":
            # A link.  Its text may be empty -- some index pages carry <a href="xxx.pdf"></a> with nothing between
            # the tags -- and that is still a link, not plain text.  Falling through here used to put the cell's raw
            # HTML into Text, so the report displayed '<a href="SAPS 6 Ballot 1948-Wi SAPS 6.pdf"></A>' as the name
            # of the fanzine issue.  The caller fills an empty name from another column.
            return

        # Just plain text, I guess
        self.Text=text.strip()
        return



    def IsEmpty(self) -> bool:
        return self.Text == "" and self.Url == ""

    def __str__(self) -> str:
        if self.Url == "":
            return f"{self.Text})"
        return f"<a href={self.Url}>{self.Text}</a>>"

    def __repr__(self) -> str:
        if self.Url == "":
            return f"TextAndHref('{self.Text}')"
        return f"TextAndHref(Text='{self.Text}', Url='{self.Url}')"


#=================================================
#==============================================================================
# Does this href point into some *other* fanzine's directory on fanac.org?
# Such a row is that other fanzine's issue, listed here for the reader's convenience.  It is counted under the
# fanzine it belongs to, so counting it here as well would count it twice.
# Only under /fanzines/: a link elsewhere on fanac.org, or off the site altogether, is a different kind of thing
# and is left alone.  The scheme is often missing -- FindLinkInString drops it, so '//fanac.org/fanzines/...' is
# the commonest form of these by far.
def IsLinkToAnotherFanzinesDirectory(url: str, dirname: str) -> bool:
    m=re.match(r"^(?:https?:)?//(?:www\.)?fanac\.org(/.*)$", url.strip(), flags=re.IGNORECASE)
    if m is None:
        return False
    parts=[x for x in m.groups()[0].split("/") if x != ""]
    if len(parts) < 2 or parts[0].lower() != "fanzines":
        return False        # Somewhere else on fanac.org
    return parts[1].lower() != dirname.lower()


def DecodeTableRow(columnHeaders: list[str], tableRow: list[TextAndHref], iRow: int, defaultcountry: str, defaultEditor: str, fanzineType: str, alphabetizeIndividually: bool, directoryUrl: str) -> FanzineIssueInfo|None:
    # We need to extract the name, url, year, and vol/issue info for each fanzine
    # We have to treat the Text column specially, since it contains the critical href we need.
    date=ExtractDate(columnHeaders, tableRow)
    ser=ExtractSerial(columnHeaders, tableRow)
    # Fantasy Rotator's numbers are the number of a Cult mailing with something added for fun, e.g., "74.3333495", "187,nein" or "273ii".
    # Only the whole number at the start counts.
    if "/fantasy_rotator" in directoryUrl.lower():
        m=re.match(r"\d+", GetCellValueByColHeader(columnHeaders, tableRow, "Whole").Text)
        if m is not None:
            ser=FanzineSerial(Whole=int(m.group()))
    fis=FanzineIssueSpec(FD=date, FS=ser)
    title=ExtractIssueNameAndHref(columnHeaders, tableRow)
    if "fanac.org/fanzines/" in title.Url.lower() and title.Url[-1] == "/":
        return None      # This is an independent fanzine index page referred to in this FIP. It will be dealt with on its own and can be skipped for now.
    pages=ExtractPageCount(columnHeaders, tableRow)
    mailings=ExtractMailings(columnHeaders, tableRow)
    country=ExtractRowCountry(columnHeaders, tableRow, defaultcountry)
    ed=defaultEditor
    if alphabetizeIndividually:
        lineEditor=ExtractEditor(columnHeaders, tableRow)
        if lineEditor != "":
            ed=lineEditor

    # Sometimes we have a reference in one directory be to a fanzine in another. (Sometimes these are duplicate, but this will be taken care of elsewhere.)
    # If the href is a complete fanac.org URL and not relative (i.e, 'http://www.fanac.org/fanzines/FAPA-Misc/FAPA-Misc24-01.html' and not 'FAPA-Misc24-01.html'),
    # we need to check to see if it has directoryURL as a prefix (in which case we delete the prefix) or it has a *different* fanac.org URL, in which case we
    # change the value of directoryURL for this fanzine.
    dirUrl=directoryUrl
    dir=urllib.parse.urlparse(dirUrl).path.split("/")[2]

    # A row linking into another fanzine's directory belongs to that fanzine, not this one.  (The link to another
    # fanzine's index page is already dealt with above; this is the link to one of its issues.)
    if title.Url != "" and IsLinkToAnotherFanzinesDirectory(title.Url, dir):
        Log(f"   Skipped: '{title.Text}' links to '{title.Url}', which is another fanzine's directory")
        return None

    if title.Url != "":
        if title.Url.startswith(directoryUrl):
            title.Url=title.Url.replace(directoryUrl, "")
            title.Url=title.Url.removeprefix("/")  # Delete any remnant leading "/"

        elif title.Url.startswith("http://www.fanac.org/") or title.Url.startswith("http://fanac.org/") or title.Url.startswith("https://www.fanac.org/") or title.Url.startswith("https://fanac.org/"):
            # OK, this is a fanac URL.  Divide it into a file and a path
            parts=urllib.parse.urlparse(title.Url).path.split("/")
            fname=parts[-1:][0]
            if not fname.lower().endswith((".html", ".htm", ".pdf")):
                LogError(f"   FanacOrgReaders: href='{title.Url}' seems to be pointing to something not ending in an allowed extension. Skipped")
                return None
            path=title.Url.replace("/"+fname, "")
            title.Url=fname
            dirUrl=path

    # In cases where there's a two-level index, the dirurl is actually the URL of an html file.
    # We need to remove that filename before using it to form other URLs
    u=urllib.parse.urlparse(dirUrl)  # u is an annoying 6-tuple which needs to be modified and then reassembled
    h, t=os.path.split(u[2])
    if t.lower().endswith(".htm") or t.lower().endswith(".html"):  # If the last part of the URL is a filename (ending in html) then we remove it since we only want the dirname
        t=""
    dirUrl=str(urllib.parse.urlunparse((u[0], u[1], os.path.join(h, t), u[3], u[4], u[5])))

    # And save the results
    fi=FanzineIssueInfo(IssueName=title.Text, DirURL=dirUrl, PageFilename=title.Url, FIS=fis, Position=iRow, Pagecount=pages, Editor=ed, Country=country, Mailings=mailings,
                        FanzineType=fanzineType, AlphabetizeIndividually=alphabetizeIndividually)
    fi.Temp=DoubleIssueNumber(columnHeaders, tableRow, title.Text, ser)     # Used by the Great Index report
    if fi.IssueName == "<not found>" and fi.FIS.Vol is None and fi.FIS.Year is None and fi.FIS.MonthNum is None:
        Log(f"   ****Skipping null table row (#1): {fi}")
        return None

    return fi


#=============================================================================================
# Extract a date from a table row.  Note that this will usually involved merging data from multiple columns.
# We return a FanzineDate
def ExtractDate(columnHeaders: list[str], row: list[TextAndHref]) -> FanzineDate:

    # Does this have a Date column?  If so, that's all we need. (I hope...)
    dateText=GetCellValueByColHeader(columnHeaders, row, "Date").Text
    if dateText is not None and len(dateText) > 0:
        # Get the date
        with suppress(Exception):
            return FanzineDate().Match(dateText)

    # Next, take the various parts and assemble them and try to interpret the result using the FanzineDate() parser
    yearText=GetCellValueByColHeader(columnHeaders, row, "Year").Text
    monthText=GetCellValueByColHeader(columnHeaders, row, "Month").Text
    dayText=GetCellValueByColHeader(columnHeaders, row, "Day").Text

    if yearText != "":  # Without a year, the month and day become meaningless
        fd=FanzineDate(YearText=yearText, MonthText=monthText, Day=dayText, DateText=dateText)
        return fd

    # We want to log bad data, but not completely missing data.
    if len(dateText) != 0 or len(yearText) != 0 or len(monthText) != 0 or len(dayText) != 0:
        LogError(f"   ***Date conversion failed: uninterpretable date columns data found in entry {row[0]}")
    return FanzineDate()        # REturn an empty FanzineDate structure


#=============================================================================================
# Extract a serial number (vol, num, whole_num) from a table row
# We return a FanzineSerial object
# This may involve merging data from multiple columns
def ExtractSerial(columnHeaders: list[str], row: list[TextAndHref]) -> FanzineSerial:

    wholeText=GetCellValueByColHeader(columnHeaders, row, "Whole").Text
    volText=GetCellValueByColHeader(columnHeaders, row, "Volume").Text
    numText=GetCellValueByColHeader(columnHeaders, row, "Number").Text
    volNumText=GetCellValueByColHeader(columnHeaders, row, "VolNum").Text
    if type(volNumText) is tuple:
        volNumText=volNumText[0]

    titleText=GetCellValueByColHeader(columnHeaders, row, ["Text", "Issue"]).Text

    ser=ExtractSerialNumber(volText, numText, wholeText, volNumText, titleText)
    if str(ser) == "":
        # Some pages head the name column "Title" instead.  Take the number from there when the page gives none itself,
        # but not from a name which ends in a year.
        titleText=GetCellValueByColHeader(columnHeaders, row, "Title").Text
        if re.search(r"[ #]\d+[a-z]?$", titleText) and not re.search(r"\b(19|20)\d\d$", titleText):
            ser=ExtractSerialNumber(volText, numText, wholeText, volNumText, titleText)
    return ser


#============================================================================================
# Find the cell containing the editor's name and return its value
def ExtractEditor(columnHeaders: list[str], row: list[TextAndHref]) -> str:

    editorText=GetCellValueByColHeader(columnHeaders, row, ["Editor", "Editors", "Author", "Authors", "Editor/Publisher"]).Text
    if editorText is None:
        return ""

    # In some cases "//" is used in place of "/"
    editorText=re.sub("/+", "/", editorText)

    return editorText


#============================================================================================
# Find the cell containing the page count and return its value
def ExtractPageCount(columnHeaders: list[str], row: list[TextAndHref]) -> int:

    pageCountText=GetCellValueByColHeader(columnHeaders, row, ["Pages", "Pp.", "Page"]).Text
    if pageCountText is None:
        # If there's no column labelled for page count, check to see if there's a "Type" column with value "CARD".
        # These are newscards and are by definition a single page.
        typeText=GetCellValueByColHeader(columnHeaders, row, "Type").Text
        if typeText is not None and typeText.lower() == "card":
            return 1    # All cards have a pagecount of 1
        return 0

    return Int0(pageCountText)


#============================================================================================
# Find the cell containing the page count and return its value
def ExtractRowCountry(columnHeaders: list[str], row: list[TextAndHref], defaultcountry: str) -> str:

    country=GetCellValueByColHeader(columnHeaders, row, ["Country"]).Text
    if country is None or country == "":
        return defaultcountry

    return country.strip()


#=============================================================================================
# Given a list of alternative possible column headers and a list of row cell values, return the first cell matching one of the headers
# If cellname is a list of names, try them all and return the first that hits
def GetCellValueByColHeader(columnHeaders: list, row: list[TextAndHref], cellnamealternatives: Union[str, list[str]]) -> TextAndHref:

    # Make sure cell names can be a list or a singleton. Make sure it is a list we can iterate over
    cellnamealternativeslist=cellnamealternatives if type(cellnamealternatives) is list else [cellnamealternatives]
    for cn in cellnamealternativeslist:        # Iterate over the list of cell names sought
        cellNameSought=CanonicizeColumnHeaders(cn)
        # Run through the list of column headers looking for a match
        for i, header in enumerate(columnHeaders):
            if CanonicizeColumnHeaders(header) == cellNameSought:
                # Deal with missing cells -- apparently due to an LST read problem with certain mal-formed LST files
                try:
                    # A Mailings cell which names several APAs ("OMPA 28, FAPA 96") needs no special handling here.
                    # ExtractMailings() splits the cell's text on commas and ampersands, so each mailing becomes its own
                    # entry and the contribution is listed under every APA it appeared in.  The cell's hyperlinks are
                    # deliberately dropped: ExtractFanzineIndexTableInfo() clears the Mailing column's Urls before this.
                    return TextAndHref(row[i])  # Note that this handles both pure text and TextAndHref cell values returning a TextAndHref value
                except:
                    return TextAndHref()

    return TextAndHref()


# ============================================================================================
# Scan the row and locate the issue cell, title and href and return them as a tuple
def ExtractIssueNameAndHref(columnHeaders: list[str], row: list[TextAndHref]) -> TextAndHref:
    if len(row) < len(columnHeaders):
        Log(f"ExtractIssueNameAndHref: Row has {len(row)} columns while we expected {len(columnHeaders)} columns. Row skipped.")
        return TextAndHref()

    # Find the column containing the issue name.  There are several possibilities.
    issue=GetCellValueByColHeader(columnHeaders, row, "Issue")
    if issue.IsEmpty():
        issue=GetCellValueByColHeader(columnHeaders, row, "Title")
    if issue.IsEmpty():
        issue=GetCellValueByColHeader(columnHeaders, row, "Text")
    if issue.IsEmpty():
       return TextAndHref("<not found>", "")

    # If we already have found a URL, we're done -- unless the link had no text between its tags, in which case the
    # issue's name has to come from one of the other columns while we keep the link we found.
    if issue.Url != "" and issue.Text != "":
        return issue
    if issue.Url != "":
        # "Display Text" is what fanac.org's own tables call the column holding the issue's full name, and is where
        # these pages put it when the link itself is left empty.
        name=GetCellValueByColHeader(columnHeaders, row, ["Display Text", "Title", "Text"])
        if name.Text != "":
            return TextAndHref(name.Text, issue.Url)
        return TextAndHref("<not found>", issue.Url)

    # We now know the there is no URL.  If there's no text, either, return an empty TextAndHref
    if issue.Text == "":
        return TextAndHref()

    # Sometimes the title of the fanzine is in one column and the hyperlink to the issue in another.
    # If we don't find a hyperlink in the title, scan the other cells of the row for the first col containing a hyperlink
    # We return the name from the issue cell and the hyperlink from the other cell
    for i in range(0, len(columnHeaders)):
        if len(row) > 0 and row[i].Url != "":
            return TextAndHref(issue.Text, row[i].Url)

    return issue     # No hyperlink found


#============================================================================================
# Find the cell containing the mailings data
def ExtractMailings(columnHeaders: list[str], row: list[TextAndHref]) -> list[str]:

    mailingVals=GetCellValueByColHeader(columnHeaders, row, "Mailing")
    if len(mailingVals.Text) == 0:
        return []

    # The mailing text is a series of APA names followed by alphanumerics separated by ampersands or commas
    mailingslist=[]

    mailingtext=mailingVals.Text
    while len(mailingtext) > 0:
        # This next little bit calls subber() each time re.sub find a match
        # This results in the matches getting appended to mailingslist
        def subber(m) -> str:
            mailingslist.append(m.groups()[0])
            return ""

        mailingtext=re.sub(r"([a-zA-Z0-9'\-:]+\s+[0-9]+[a-zA-Z]*)[,&]\s*", subber, mailingtext)
        if len(mailingtext) > 0:
            mailingslist.append(mailingtext)
            break

    return mailingslist


#==============================================================================
# A number is often written with letters attached -- '18a', and once on the site the other way round as 'a18'.
# Nothing read a suffix off the number columns: InterpretNumber turned '18a' into 18 and threw the letter away,
# and it couldn't read 'a18' at all.  Split them up here: the digits to be read as the number, the letters to be
# stored as its suffix.
# Letters at one end only.  Something like 'a18b' is left alone, to be logged as an uninterpretable number.
def SplitAlphaFromNumber(text: str|None) -> tuple[str|None, str]:
    if text is None:
        return None, ""
    text=text.strip()
    m=re.match(r"^([0-9]+)([a-zA-Z]+)$", text)          # 18a, the usual way round
    if m is not None:
        return m.groups()[0], m.groups()[1]
    m=re.match(r"^([a-zA-Z]+)([0-9]+)$", text)          # a18
    if m is not None:
        return m.groups()[1], m.groups()[0]
    return text, ""


#==============================================================================
# Given the contents of various table columns, attempt to extract serial information
# This uses InterpretSerial for detailed decoding
# Find the numbers of a double (or longer) issue in a name or a number column: "Fanews 195-196" --> "195-196".  Returns "" if there are none.
def FindNumberRange(text: str) -> str:
    if re.fullmatch(r"\d+(, \d+)+ and \d+", text.strip()):     # "7, 8 and 10"
        return text.strip()

    # The number before a fraction ("4 2/3") doesn't count, nor do the parts of a date ("8/16/78")
    m=re.search(r"(?<![\d./])(?<!\d[ -])(\d+(?:\.\d+)?)((?: ?- ?\d+(?:\.\d+)?)+| ?(?:&|/|\band\b) ?\d+)(?![\d/-]|\.\d)", text)
    if m is None:
        return ""
    first=m.group(1)
    last=re.findall(r"[\d.]+", m.group(2))[-1]
    if 1 < len(last) < len(first):      # "253-59" is 253-259
        last=first[:-len(last)]+last
    if float(first) >= float(last):     # "Descant 15-1" is a volume and number
        return ""
    if "-" not in m.group(2) and float(last) != float(first)+1:     # "1 & 3" is two issues
        return ""
    if any(1900 <= float(x) <= 2100 for x in (first, last)):        # Years
        return ""
    return first+"-"+last


#=============================================================================================
# The full number of a double (or longer) issue, e.g., "V3#2-3 (#22-23)".  Returns "" for an ordinary issue.
# A FanzineSerial holds single numbers only, so it keeps just one of a double issue's numbers.
def DoubleIssueNumber(columnHeaders: list[str], row: list[TextAndHref], name: str, ser: FanzineSerial) -> str:
    wholeText=GetCellValueByColHeader(columnHeaders, row, "Whole").Text
    whole=FindNumberRange(wholeText)
    num=FindNumberRange(GetCellValueByColHeader(columnHeaders, row, "Number").Text)
    if ser.Vol is None and whole == "":     # Without a volume, the number is the whole number
        whole, num=num, ""

    # The name wins over the columns, but "V10#3-4" gives the numbers within the volume
    if re.search(r"\bV\d+\s*#\d+ ?-", name) is None:
        whole=FindNumberRange(name) or whole
    if whole == "" and num == "":
        return ""

    if whole == "" and wholeText != "" and ser.Whole is not None:
        whole=str(ser.Whole)+ser.WSuffix
    if ser.Vol is None or (num == "" and ser.Num is None):
        return "#"+whole
    return f"V{ser.Vol}#{num or str(ser.Num)+ser.NumSuffix}"+(f" (#{whole})" if whole != "" else "")


#============================================================================================
# Remove a date from the end of an issue's name, e.g., "Tyke February 1958", "Club Notice 09/28/90", "Science Fiction News Jan 69"
# or "TAFF Ballot 1985-1986", so that the year isn't taken for the issue's number.
def RemoveTrailingDate(name: str) -> str:
    month=r"(?:Jan(?:uary)?|Feb(?:ruary)?|Mar(?:ch)?|Apr(?:il)?|May|June?|July?|Aug(?:ust)?|Sep(?:t(?:ember)?)?|Oct(?:ober)?|Nov(?:ember)?|Dec(?:ember)?)\.?"
    year=r"(?:18|19|20)\d\ds?"
    for pattern in (
        r"\b\d{1,2}/\d{1,2}/\d{2}(?:\d{2})?",         # 09/28/90
        r"\b"+year+r" ?[-/] ?\d{1,2}",                 # 1977/78, 1945-11
        r"\b(?:\d{1,2} )?"+month+r"(?: \d{1,2})?,? ?"+year,    # January 1, 1966 or 9 May 2002
        r"\b"+month+r" '?[3-9]\d",                     # Jan 69
        r"(?<![A-Za-z]-)(?<!#)\b"+year,                # 1985, but "TNFF-1905" is Volume 19, Number 5
        r"'\d\d",                                      # '73
        r"\b\dQ\d\d",                                 # 1Q70
        r"(?<!\d )\b\d{1,2}/\d\d",                    # 2/80
    ):
        m=re.search(pattern+r"$", name.strip(), re.IGNORECASE)
        if m is not None:
            return RemoveTrailingDate(name.strip()[:m.start()].rstrip(" ,-:"))     # It may be the end of a range, "Dec 81-Jan 82"
    return name


#============================================================================================
def ExtractSerialNumber(volText: str, numText: str, wholeText: str, volNumText: str, titleText: str) -> FanzineSerial:
    wholeInt=None
    volInt=None
    numInt=None
    numsuffix=None
    maybeWholeInt=None
    wsuffix=None

    # Take the letters off a number like '18a' before anything below tries to read it, keeping them for the suffix
    numText, numalpha=SplitAlphaFromNumber(numText)
    wholeText, wholealpha=SplitAlphaFromNumber(wholeText)
    numFromColumn=None      # What each column's own number came to, remembered because the title can replace it below

    if wholeText is not None:
        wholeInt=InterpretNumber(wholeText)
    wholeFromColumn=wholeInt

    if volNumText is not None:
        ser=FanzineSerial().Match(volNumText)
        if ser.Vol is not None and ser.Num is not None:  # Otherwise, we don't actually have a volume+number
            volInt=ser.Vol
            numInt=ser.Num
            numsuffix=ser.NumSuffix

    if volText is not None:
        volInt=InterpretInteger(volText)

    # If there's no vol, anything under "Num", etc., must actually be a whole number
    if volText is None:
        with suppress(Exception):
            maybeWholeText=numText
            maybeWholeInt=int(maybeWholeText)
            numFromColumn=maybeWholeInt
            numText=None

    # But if there *is* a volume specified, than any number not labelled "whole" must be a number within the volume
    if volText is not None and numText is not None:
        numInt=InterpretInteger(numText)
        numFromColumn=numInt

    # OK, now figure out the vol, num and whole.
    # First, if a Vol is present, and an unambigious Num is absent, the an ambigious Num must be the Vol's num
    if volInt is not None and numInt is None and maybeWholeInt is not None:
        numInt=maybeWholeInt
        maybeWholeInt=None

    # If the wholeInt is missing and maybeWholeInt hasn't been used up, make it the wholeInt
    if wholeInt is None and maybeWholeInt is not None:
        wholeInt=maybeWholeInt

    # Next, look at the title -- titles often have a serial designation at their end.

    if titleText is not None:
        # Possible formats:
        #   n   -- a whole number
        #   n.m -- a decimal number
        #   Vn  -- a volume number, but where's the issue?
        #   Vn[,] #m  -- a volume and number-within-volume
        #   Vn.m -- ditto
        serialText=titleText if not isinstance(titleText, list) else titleText[0]
        # A crossover/joint issue names two zines after an '&' or '/', e.g. "Beagle's World Revisited
        # 27 & G'nel 48".  The serial belongs to the first (this page's zine), so match only the part
        # before the separator when that part already ends in a number (otherwise leave it alone).
        head=re.split(r"\s+(?:[&/]|(?:bound|combined) with)\s+", serialText, maxsplit=1)[0]
        if head != serialText and re.search(r"\d\s*$", head):
            serialText=head
        # Some indexes have fanzine names ending in a date, which isn't a serial number.  But there may be one before the date.
        dateless=RemoveTrailingDate(serialText)
        if dateless != serialText:
            serialText=dateless if re.search(r"(?:^|[ #N])\d{1,3}$", dateless) and " cw " not in dateless else ""     # cw=combined with

        # "Shangri-L'Affaires 39 Series B" is number 39.  Match() finds no number in it, and takes the C of "4 Series C" for the Roman numeral 100.
        serialText=re.sub(r"(\d[a-z]?) Series [A-Z]$", r"\1", serialText.strip())

        # A title ending in "V4#5" gives a volume and number.  Match() only looks for that at the start of its string,
        # and takes the 5 for a whole number otherwise, so hand it just that part.
        m=re.search(r"\bV\d+\s*#\d+\w?$", serialText.strip())
        ser=FanzineSerial().Match(serialText if m is None else m.group())
        # Nor does it know a decimal with a letter: it takes "23.1A" for "1A"
        m=re.search(r"(?<![\d.])(\d+\.\d+)([A-Za-z])$", serialText.strip())
        if m is not None:
            ser=FanzineSerial(Num=float(m.group(1)), WSuffix=m.group(2))
        # "Vol. 35, No. 52", "V1, #2", "V2N2" and "2:9" are also a volume and number.  Match() takes only the last number.
        m=re.search(r"(?:\bV(?:ol(?:ume)?\.?)? ?(\d+)(?:, ?#|,? ?#?N(?:o\.?)? ?)|(?<= )(\d):)(\d+)$", serialText.strip(), re.IGNORECASE)
        if m is not None:
            ser=FanzineSerial(Vol=int(m.group(1) or m.group(2)), Num=int(m.group(3)))
        # "101 1/2" is one number, too
        m=re.search(r"(?<![\d.])(\d+) (\d+)/(\d+)$", serialText.strip())
        if m is not None:
            ser=FanzineSerial(Whole=round(int(m.group(1))+int(m.group(2))/int(m.group(3)), 3))

        # When the name has the number from the column and then another one, the other one is something else's, e.g., "FR 186 - RPM 15"
        # A part number ("Warhoon 28, part 1") is left as it is.
        if wholeInt is not None and ser.Whole is not None and ser.Whole != wholeInt \
                and re.search(r"(?<![\d./-])"+re.escape(str(wholeInt))+(r"0*" if "." in str(wholeInt) else "")+r"(?![\d/]|[-.]\d)", serialText) is not None \
                and re.search(r"\b(?:part|pt|book|supplement)\.? ?\d+$", serialText.strip(), re.IGNORECASE) is None:
            ser=FanzineSerial()

        # Some indexes have fanzine names ending in <month> <year>.  We'll detect these by looking for a trailing number between 1930 and 2050, and reject
        # getting vol/ser, etc., from the title if we find it.
        if ser.Num is None or ser.Num < 1930 or ser.Num > 2050:

            if ser.Vol is not None and ser.Num is not None:
                if volInt is None:
                    volInt=ser.Vol
                if numInt is None:
                    numInt=ser.Num

                if volInt != ser.Vol:
                    LogError("***Inconsistent serial designations: Volume='"+str(volInt)+"' which is not Vol='"+str(ser.Vol)+"'")
                if numInt != ser.Num:
                    LogError("***Inconsistent serial designations: Number='"+str(numInt)+"' which is not Num='"+str(ser.Num)+"'")

            elif ser.Num is not None:
                if wholeInt is None:
                    wholeInt=ser.Num

                if wholeInt != ser.Num:
                    LogError("***Inconsistent serial designations: Whole='"+str(wholeInt)+"'  which is not Num='"+str(ser.Num)+"'")

            if ser.Whole is not None:
                wholeInt=ser.Whole

            numsuffix=ser.NumSuffix
            wsuffix=ser.WSuffix

    # The letters taken off a number become the suffix of whichever field that number ended up in.  (A number
    # column with no volume beside it is read as the whole number, so it can land in either.)  The column says
    # this more directly than the title does, so it wins over a suffix picked out of the title above.
    # But only while the number itself is still the one the letters were written on: the title can replace it
    # (BSFA Bulletin's Whole column says '32s' while its title ends "Info 4"), and then they aren't its letters.
    if wholealpha != "" and wholeInt is not None and wholeInt == wholeFromColumn:
        wsuffix=wholealpha
    if numalpha != "" and numFromColumn is not None:
        if numInt == numFromColumn:
            numsuffix=numalpha
        elif wholeInt == numFromColumn:
            wsuffix=numalpha

    # A number is only a number within a volume if there is a volume.  Without one, it's the whole number.
    if volInt is None and wholeInt is None and numInt is not None:
        wholeInt, wsuffix=numInt, numsuffix
        numInt, numsuffix=None, None

    return FanzineSerial(Vol=volInt, Num=numInt, NumSuffix=numsuffix, Whole=wholeInt, WSuffix=wsuffix)


#======================================================================================
def FetchFileFromServer(directoryUrl: str) -> str|None:
    # Download the index.html, which is
    # * The fanzine's Issue Index Table page
    # * A singleton page
    # * The root of a tree with multiple Issue Index Pages
    Log(f"    opening {directoryUrl}", noNewLine=True)
    try:
        h=requests.get(directoryUrl, timeout=1, headers={'Cache-Control': 'no-cache'})
    except Exception as e:
        LogError(f"\n***FetchFileFromServer failed ({type(e).__name__}: {e}). Retrying after 1.0 sec: {directoryUrl}")
        time.sleep(0.5)
        try:    # Do first retry
            h=requests.get(directoryUrl, timeout=2, headers={'Cache-Control': 'no-cache'})
        except Exception as e:
            try:  # Do second retry
                LogError(f"\n***FetchFileFromServer failed again ({type(e).__name__}: {e}). Retrying after 2.0 sec: {directoryUrl}")
                time.sleep(2.0)
                h=requests.get(directoryUrl, timeout=4, headers={'Cache-Control': 'no-cache'})
            except Exception as e:
                try:  # Do a second second retry
                    LogError(f"\n***FetchFileFromServer failed again ({type(e).__name__}: {e}). Retrying after 2.0 sec: {directoryUrl}")
                    time.sleep(2.0)
                    h=requests.get(directoryUrl, timeout=4, headers={'Cache-Control': 'no-cache'})
                except Exception as e:
                    try:  # Do third retry
                        LogError(f"\n***FetchFileFromServer failed again ({type(e).__name__}: {e}). Retrying after 5.0 sec: {directoryUrl}")
                        time.sleep(5.0)
                        h=requests.get(directoryUrl, timeout=8, headers={'Cache-Control': 'no-cache'})
                    except Exception as e:
                        LogError(f"\n***FetchFileFromServer failed five times ({type(e).__name__}: {e}). Load attempt aborted: {directoryUrl}")
                        return None
    Log("...loaded", noNewLine=True)

    # fanac.org sends "Content-Type: text/html" with no charset, so requests would fall back to ISO-8859-1 and
    # mangle every accent.  The pages are UTF-8, so decode as that -- but do not simply force it: an older page
    # which is still ISO-8859-1 would then turn each of its accented characters into U+FFFD silently, losing the
    # character for good.  Fall back instead, and say so, so that the page can be fixed at the source.
    try:
        x=h.content.decode("utf-8")
    except UnicodeDecodeError:
        x=h.content.decode("cp1252", errors="replace")
        LogError(f"\n***FetchFileFromServer: {directoryUrl} is not valid UTF-8.  Read as cp1252 instead;"
                 f" any character that is neither will have been lost.  The page should be re-saved as UTF-8.")
    x=HtmlToUnicode2(x)

    return str(x)
