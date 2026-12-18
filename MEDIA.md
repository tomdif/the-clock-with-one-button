# The Geometry Behind Numbers

**[Watch on GitHub Pages](https://tomdif.github.io/the-clock-with-one-button/)** · [Read the transcript](docs/media/geometry/Transcript.txt) · [Try the prime dials](https://tomdif.github.io/the-clock-with-one-button/prime-dials.html)

The film runs for 9 minutes and 35.667 seconds. Its 46 animated scenes span 13,816 frames at 24 frames per second. The ten chapters have 167 English caption cues. The script, pictures, stereo score and mechanical sounds were made for this production. Kokoro provided synthetic English narration.

## Choose a copy

| Edition | Picture | Captions |
|---|---|---|
| [Web player](https://tomdif.github.io/the-clock-with-one-button/) · [MP4](docs/media/geometry/film.mp4) · 90.6 MB | 1920 × 1080 | English [WebVTT](docs/media/geometry/English.vtt) track |
| [Downloadable master](https://github.com/tomdif/the-clock-with-one-button/releases/download/v3.0.0/The_Geometry_Behind_Numbers.mp4) · 216.9 MB | 1920 × 1080 | Selectable embedded subtitles and ten chapters |
| [Captioned copy](https://github.com/tomdif/the-clock-with-one-button/releases/download/v3.0.0/The_Geometry_Behind_Numbers_Captioned.mp4) · 66.3 MB | 1280 × 720 | Captions always in the picture |

The [release](https://github.com/tomdif/the-clock-with-one-button/releases/tag/v3.0.0) includes [checksums](https://github.com/tomdif/the-clock-with-one-button/releases/download/v3.0.0/SHA256SUMS.txt), the poster, the [transcript](docs/media/geometry/Transcript.txt), [SRT](docs/media/geometry/English.srt) and both WebVTT files. Select a chapter beside the film or in the transcript to jump to that point. **Copy link** saves the current position. A shared link like [the missing distance](https://tomdif.github.io/the-clock-with-one-button/#t=339.542) opens paused.

## Animation, sound and mathematics

The [production archive](https://github.com/tomdif/the-clock-with-one-button/releases/download/v3.0.0/Production.zip) includes the source script, per-line timings, original vector animation, dry narration, instrumental stem, sound generator, subtitle generator, export checks and rebuild instructions. It excludes fonts and voice model weights. A recorded voice track is supplied so the model is optional.

When two lights appear on nearby rings, a meeting means that their angles agree. The dials in the puzzle show a representative lap and the remaining steps. The reveal shows 72 steps between 73 points. The [interactive dials](https://tomdif.github.io/the-clock-with-one-button/prime-dials.html) cover 2, 3 and 5. Distinguishing every possible distance without a size bound uses the whole family of prime tests.

The final grid shows the mathematically predicted ties for first place on a small window of the infinite chain. It illustrates an [exact theorem with specified inputs](chain/research/IncidenceReadout/). The drawings are schematic. Lean checks mathematical declarations. The [verification guide](VERIFY.md) distinguishes the portable replay from the research modules with additional dependencies.

## After the film

[Which bead is one?](https://tomdif.github.io/the-clock-with-one-button/mirror.html) extends the [chapter on slides](https://tomdif.github.io/the-clock-with-one-button/#t=207.542) with a question about arithmetic on the beads. Keep your two inputs fixed and reverse which neighbour of zero gets the name one. The coloured rings mark the physical positions of the results. The [proof and its assumptions](chain/README.md#one-mark-or-two) explain what changes. This is a separate experiment. The v3.0.0 film, captions and timings are unchanged.

## Previous editions

[The Clock With One Button · 19:28](https://tomdif.github.io/the-clock-with-one-button/extended.html) is still hosted with its original chapters and transcript. It gives more time to imperfect tests, the two rulers and the metric characterisation of the circle. Use the [extended page](https://tomdif.github.io/the-clock-with-one-button/extended.html#t=486.917) for saved timestamps from that version. Times beyond the new film redirect there automatically. The [extended release](https://github.com/tomdif/the-clock-with-one-button/releases/tag/v2.0.0) and [first release](https://github.com/tomdif/the-clock-with-one-button/releases/tag/v1.0.0) remain available.

## Research companion

The [companion page](https://tomdif.github.io/the-clock-with-one-button/companion.html) has two more experiments. Reverse a hand to see which probability detects the change, then try fitting a pair of marks on the three-sphere. Drag the angle slider or use its arrow keys. The Fit left, Best fit and Fit right buttons change the alignment of the two marks. The [research note](companion/README.md) explains the models, assumptions and reproducible checks. These experiments are separate from the original cut of the film.

## Run locally

The site is plain HTML, CSS and JavaScript. It has no external media player, tracking scripts or build step. From the root of the repository run

~~~sh
python3 -m http.server 8000 --bind 127.0.0.1 --directory docs
~~~

Visit [localhost](http://127.0.0.1:8000/). Browsers may restrict subtitle tracks when opening an HTML file directly. For seeking before the film finishes downloading, use a server that supports HTTP byte ranges.

The published site uses [GitHub Pages branch publishing](https://docs.github.com/en/pages/getting-started-with-github-pages/configuring-a-publishing-source-for-your-github-pages-site) from the `docs` directory on `main`. Asset paths are relative to the project site. To host a fork, update the canonical and preview URLs, project links and release links. The [chapter timings](docs/media/geometry/chapters.vtt) correspond to the master. If changing the cut, update those timings, the caption tracks, the HTML transcript and chapter links together.
