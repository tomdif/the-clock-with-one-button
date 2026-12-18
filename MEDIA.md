# Watching and hosting the film

**[Watch on GitHub Pages](https://tomdif.github.io/the-clock-with-one-button/)** · [Read the transcript](docs/media/Transcript.txt) · [Try the two rulers](https://tomdif.github.io/the-clock-with-one-button/two-rulers.html)

The film runs for 10 minutes and 34 seconds. It has nine chapters, 15,214 frames at 24 frames per second, English narration and 180 English caption cues. The illustrations, animation, music and mechanical sounds were generated programmatically. Kokoro provided synthetic narration. The repository provides the finished film and the mathematical source code.

## Choose a copy

| Edition | Format | Captions |
|---|---|---|
| [Browser edition](docs/media/clock.mp4) · 94.5 MB | 1920 × 1080, H.264/AAC | Turn on English in the [player](https://tomdif.github.io/the-clock-with-one-button/). The [WebVTT](docs/media/English.vtt) file is separate. |
| [Original master](https://github.com/tomdif/the-clock-with-one-button/releases/download/v1.0.0/The_Clock_With_One_Button.mp4) · 298 MB | 1920 × 1080, higher bitrate | Selectable embedded English subtitles in compatible players |
| [Captioned copy](https://github.com/tomdif/the-clock-with-one-button/releases/download/v1.0.0/The_Clock_With_One_Button_Captioned.mp4) · 70.2 MB | 1280 × 720 | English text always visible |

The [release page](https://github.com/tomdif/the-clock-with-one-button/releases/tag/v1.0.0) includes checksums for the master, captioned copy, [SRT](docs/media/English.srt) and transcript. Keep external captions beside the video if you use a player that expects separate tracks. The spoken narration ends before the music.

## Navigation

Use the numbered times beside the film to jump to a chapter, or expand the transcript and select a heading. Copy link saves a link to the current moment, such as [the start of the three-stop test](https://tomdif.github.io/the-clock-with-one-button/#t=485.125). The link opens at that point and waits for the viewer to press play. The two-ruler experiment runs entirely in the browser. Its numbers are rounded for display. [Exact fraction tests](proofs/check.py) check the specific arithmetic examples separately.

## Research companion

The [companion page](https://tomdif.github.io/the-clock-with-one-button/companion.html) has two more experiments. Reverse a hand to see which probability detects the change, then try fitting a pair of marks on the three-sphere. Drag the angle slider or use its arrow keys. The Fit left, Best fit and Fit right buttons change the alignment of the two marks. The [research note](companion/README.md) explains the models, assumptions and reproducible checks. These experiments are separate from the original cut of the film.

## Run locally

The site is plain HTML, CSS and JavaScript. It has no external media player, tracking scripts or build step. From the root of the repository run

~~~sh
python3 -m http.server 8000 --bind 127.0.0.1 --directory docs
~~~

Visit [localhost](http://127.0.0.1:8000/). Browsers may restrict subtitle tracks when opening an HTML file directly. For seeking before the film finishes downloading, use a server that supports HTTP byte ranges.

The published site uses [GitHub Pages branch publishing](https://docs.github.com/en/pages/getting-started-with-github-pages/configuring-a-publishing-source-for-your-github-pages-site) from the `docs` directory on `main`. Asset paths are relative to the project site. To host a fork, update the canonical and preview URLs, project links and release links. The [chapter timings](docs/media/chapters.vtt) correspond to the master. If changing the cut, update those timings, the caption tracks, the HTML transcript and chapter links together.
