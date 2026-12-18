# Watching and hosting the film

**[Watch on GitHub Pages](https://tomdif.github.io/the-clock-with-one-button/)** · [Read the transcript](docs/media/Transcript.txt) · [Try the two rulers](https://tomdif.github.io/the-clock-with-one-button/two-rulers.html)

The film runs for 19 minutes and 28 seconds. It has 16 chapters, 28,043 frames at 24 frames per second, English narration and 325 English caption cues. The illustrations, animation, music and mechanical sounds were generated programmatically. Kokoro provided synthetic narration. The repository provides the finished film and the mathematical source code.

## Choose a copy

| Edition | Format | Captions |
|---|---|---|
| [Browser edition](docs/media/clock.mp4) · 96.4 MB | 1920 × 1080, H.264/AAC | Turn on English in the [player](https://tomdif.github.io/the-clock-with-one-button/). The [WebVTT](docs/media/English.vtt) file is separate. |
| [Expanded master](https://github.com/tomdif/the-clock-with-one-button/releases/download/v2.0.0/The_Clock_With_One_Button.mp4) · 534 MB | 1920 × 1080, higher bitrate | Selectable embedded English subtitles in compatible players |
| [Captioned copy](https://github.com/tomdif/the-clock-with-one-button/releases/download/v2.0.0/The_Clock_With_One_Button_Captioned.mp4) · 127 MB | 1280 × 720 | English text always visible |

The [release page](https://github.com/tomdif/the-clock-with-one-button/releases/tag/v2.0.0) includes checksums for the master, captioned copy, [SRT](docs/media/English.srt) and transcript. Keep external captions beside the video if you use a player that expects separate tracks. The spoken narration ends before the music.

## Animation and sound

The [production archive](https://github.com/tomdif/the-clock-with-one-button/releases/download/v2.0.0/Production.zip) includes the storyboard script, per-line timings, Python animation and sound source, narration and instrumental stems, plus rebuild instructions. It excludes model weights and fonts. The proof archive and the film are different artifacts. Lean checks the mathematical declarations. The on-screen drawings, narration and editing are explanatory.

The default player presents the expanded cut. The [first cut](https://github.com/tomdif/the-clock-with-one-button/releases/tag/v1.0.0) remains available for people who saved original timestamps. New timestamps refer to the 19:28 edit.

## Navigation

Use the numbered times beside the film to jump to a chapter, or expand the transcript and select a heading. Copy link saves a link to the current moment, such as [the start of the circle recognition chapter](https://tomdif.github.io/the-clock-with-one-button/#t=486.917). The link opens at that point and waits for the viewer to press play. The [prime dials](https://tomdif.github.io/the-clock-with-one-button/prime-dials.html) and two-ruler experiment run entirely in the browser. The dials display just the 2, 3 and 5 branches. The two-ruler numbers are rounded for display. [Exact fraction tests](proofs/check.py) check the specific arithmetic examples separately.

## Research companion

The [companion page](https://tomdif.github.io/the-clock-with-one-button/companion.html) has two more experiments. Reverse a hand to see which probability detects the change, then try fitting a pair of marks on the three-sphere. Drag the angle slider or use its arrow keys. The Fit left, Best fit and Fit right buttons change the alignment of the two marks. The [research note](companion/README.md) explains the models, assumptions and reproducible checks. These experiments are separate from the original cut of the film.

## Run locally

The site is plain HTML, CSS and JavaScript. It has no external media player, tracking scripts or build step. From the root of the repository run

~~~sh
python3 -m http.server 8000 --bind 127.0.0.1 --directory docs
~~~

Visit [localhost](http://127.0.0.1:8000/). Browsers may restrict subtitle tracks when opening an HTML file directly. For seeking before the film finishes downloading, use a server that supports HTTP byte ranges.

The published site uses [GitHub Pages branch publishing](https://docs.github.com/en/pages/getting-started-with-github-pages/configuring-a-publishing-source-for-your-github-pages-site) from the `docs` directory on `main`. Asset paths are relative to the project site. To host a fork, update the canonical and preview URLs, project links and release links. The [chapter timings](docs/media/chapters.vtt) correspond to the master. If changing the cut, update those timings, the caption tracks, the HTML transcript and chapter links together.
