"""Verify the player, the transcript, cue timings and chapter links with plain Python."""
from html import unescape
from pathlib import Path
import re

SITE = Path(__file__).resolve().parents[1] / "docs"
MEDIA = SITE / "media"


def check(ok, why):
    if not ok:
        raise SystemExit("Film check failed. " + why)


def ms(stamp):
    h, m, s, f = map(int, re.split(r"[:,.]", stamp))
    return 3600000 * h + 60000 * m + 1000 * s + f


def words(lines):
    return " ".join(" ".join(lines).split())


def main():
    page = (SITE / "index.html").read_text()
    movie = MEDIA / "clock.mp4"
    check(0 < movie.stat().st_size < 100 * 1024**2, "Unexpected web edition size.")
    with movie.open("rb") as stream:
        lead = stream.read(2048)
        check(lead[4:8] == b"ftyp" and b"moov" in lead, "The player needs a fast-start MP4.")
    chapters = (MEDIA / "chapters.vtt").read_text().strip().split("\n\n")
    check(chapters.pop(0) == "WEBVTT" and len(chapters) == 16, "Check chapter count.")
    links = re.findall(r'data-seek="([\d.]+)"><span class="ts">([^<]+)</span>(.*?)</a>', page)
    check(len(links) == 2 * len(chapters), "Each chapter needs two links.")
    previous = 0
    for i, row in enumerate(chapters):
        timing, title = row.splitlines()
        start, stop = map(ms, timing.split(" --> "))
        check(previous == start < stop, "Gap or overlap at chapter " + title)
        for t, stamp, label in (links[i], links[i + len(chapters)]):
            check(unescape(re.sub("<[^>]*>", "", label)).strip() == title, "Title mismatch.")
            check(round(float(t)*1000) == start, "Seek mismatch for " + title)
            check(stamp == timing[3:8], "Displayed timestamp mismatch for " + title)
        previous = stop
    check(previous == round(28043 * 1000 / 24), "Wrong final frame.")
    captions = (MEDIA / "English.srt").read_text().strip()
    web = (MEDIA / "English.vtt").read_text().strip()
    check("WEBVTT\n\n" + re.sub(r"(\d\d:\d\d:\d\d),(\d{3})", r"\1.\2", captions) == web,
          "SRT and VTT content differ.")
    lines, last = [], 0
    cues = captions.split("\n\n")
    for index, cue in enumerate(cues, 1):
        number, timing, *body = cue.splitlines()
        begin, end = map(ms, timing.split(" --> "))
        check(number == str(index) and last <= begin < end <= previous, "Cue " + number)
        check(1 <= len(body) <= 2 and max(map(len, body)) <= 42, "Caption layout at " + number)
        lines.extend(body)
        last = end
    speech = page.split('<div class="speech">')[1].split("</details>")[0]
    text = (MEDIA / "Transcript.txt").read_text().splitlines()[2:]
    displayed = words(unescape(p) for p in re.findall(r"<p>(.*?)</p>", speech))
    download = words(p for p in text if p and not p.startswith("00:"))
    check(len(cues) == 325 and words(lines) == displayed == download, "Transcript mismatch.")
    print("Film check passed. 16 chapter pairs, 325 caption cues, both transcripts and the web header.")


if __name__ == "__main__":
    main()
