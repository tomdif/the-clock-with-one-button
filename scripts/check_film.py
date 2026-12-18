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


def check_cut(page_name, folder, mp4, frames, chapter_count, cue_count):
    page = (SITE / page_name).read_text()
    movie = folder / mp4
    for name in (mp4, "chapters.vtt", "Poster.jpg", "English.vtt", "English.srt", "Transcript.txt"):
        path = folder / name
        check(path.is_file() and path.relative_to(SITE).as_posix() in page,
              f"{page_name} is missing {name}.")
    check(f'data-duration="{frames / 24:.3f}"' in page, "Player duration is out of date.")
    check(0 < movie.stat().st_size < 100 * 1024**2, "Unexpected web edition size.")
    with movie.open("rb") as stream:
        lead = stream.read(2048)
        check(lead[4:8] == b"ftyp" and b"moov" in lead, "The player needs a fast-start MP4.")
    chapters = (folder / "chapters.vtt").read_text().strip().split("\n\n")
    check(chapters.pop(0) == "WEBVTT" and len(chapters) == chapter_count, "Check chapter count.")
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
    check(previous == round(frames * 1000 / 24), "Wrong final frame.")
    captions = (folder / "English.srt").read_text().strip()
    web = (folder / "English.vtt").read_text().strip()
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
    text = (folder / "Transcript.txt").read_text().splitlines()[2:]
    displayed = words(unescape(p) for p in re.findall(r"<p>(.*?)</p>", speech))
    download = words(p for p in text if p and not p.startswith("00:"))
    check(len(cues) == cue_count and words(lines) == displayed == download, "Transcript mismatch.")
    print(f"Film check passed for {page_name} with {chapter_count} chapter pairs, "
          f"{cue_count} caption cues, matching transcripts and a fast-start header.")


def main():
    check_cut("index.html", MEDIA / "geometry", "film.mp4", 13816, 10, 167)
    check_cut("extended.html", MEDIA, "clock.mp4", 28043, 16, 325)


if __name__ == "__main__":
    main()
