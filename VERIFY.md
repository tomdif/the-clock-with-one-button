# Verifying the release

[Project](README.md) · [Theorem index](proofs/INDEX.md) · [Workflow](.github/workflows/verify.yml)

Use a recent Git, Python 3.9 or newer, and [elan](https://github.com/leanprover/elan). Run the following in a terminal. The proof verification script uses only the Python standard library. The first setup downloads the Lean toolchain, Mathlib and its dependencies.

~~~sh
git clone https://github.com/tomdif/the-clock-with-one-button.git
cd the-clock-with-one-button
python3 scripts/verify.py --cache
python3 scripts/verify.py
lake build
~~~

The [toolchain](lean-toolchain) selects Lean 4.34.1. The [Lake configuration](lakefile.toml) pins [Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and the [manifest](lake-manifest.json) records the other dependencies. The 75 portable project modules are build targets. Use `lake build ChainProof` for the chain and its imports. Use `lake build OrbitCore` for the 69 original film modules alone. No private packages or research archives are required.

## Four checks and their scope

| Command | What happens |
|---|---|
| `python3 scripts/verify.py --audit-only` | Recompute file hashes and the theorem index, compare the names and allowed axioms in stored logs, run the exact finite examples and reproduce the rational sphere certificate. Requires only Python. |
| `python3 scripts/verify.py --cache` | Ask Lake for the pinned dependencies and fetch cached builds for the imported Mathlib modules and their dependencies. |
| `python3 scripts/verify.py` | Do the inventory and example checks, combine the sources in dependency order in a temporary directory, compile with warnings as errors, and compare the new reports line for line with the stored reports. |
| `lake build` | Build each Lean module at its own import boundary with warnings as errors. This catches dependencies a combined replay can mask. |

For a slower, independent check, `python3 scripts/verify.py --separate` compiles each module in sequence in a fresh directory, comparing each report immediately. The default combined replay keeps only external Mathlib imports and encloses each module body in a section. The separate replay retains the original imports. Both remove the temporary directory automatically. The GitHub workflow runs the standard replay and Lake build.

To use an existing installation, set `DEPS` to the complete absolute Lean dependency search path and `LEAN_BIN` to the matching Lean executable. For a clean test prefer the pinned checkout and leave these variables unset.

## Reading the evidence

Open [Synthesis.lean](proofs/Synthesis.lean#L72) and its [report](proofs/provenance/Synthesis.log). In Lean, the text before `:= by` states the claim, including its hypotheses. The text after it supplies the proof. The final `#print axioms` commands ask Lean which axioms the named declarations depend on, including indirect dependencies.

The release includes 332 named axiom reports across 11,267 lines of Lean in the portable build. The original circle modules contribute 223, the [chain](chain/) and [finite dials](chain/Dial.lean) contribute 60 and the [research companion](proofs/INDEX.md#research-companion) adds 49. The count includes the coordinate equivalence definition in the chain proof. Each stored report uses at most `propext`, `Classical.choice` and `Quot.sound`. Supporting lemmas are elaborated as part of the source. The report count includes intermediate theorems. A scanner also rejects several placeholder and trust-extension tokens in the current sources. The actual proof check comes from running Lean.

The [finite checks](proofs/check.py) include 93,100 three-stop requests on even grids, 41,472 tests of betweenness, 2,016 translated winding tests, and the million-fold example with exact fractions. The [expected output](proofs/provenance/check.log) is committed. These examples help detect transcription errors. They cannot establish a statement about every continuous map or every point of a space.

## The chain and the geometric supplement

[Chain.lean](chain/Chain.lean) imports the original doubling theorem and Mathlib. Its sections reconstruct the chain, translations, prime comparisons, levels and the clock-to-graph map. Its [57 reports](chain/replay.txt) are compared as part of the ordinary replay. Nine of these cover the [marking experiment](chain/README.md#one-mark-or-two). The [statement with one mark](chain/Chain.lean#L1649) quantifies over the operations compatible with a consistent direction and the [four successor rules](chain/Chain.lean#L259). The interactive picture uses a finite window. The Lean statement assumes an infinite set.

The Python audit also checks the exact results of [the finite interval and cycle controls](chain/research/IncidenceReadout/check.py), [the dial counts](chain/research/Depth/check.py) and [the prime profile and threshold controls](chain/research/BranchContact/check.py). The more extensive arithmetic proof uses external modules. Its [replay instructions](chain/research/) explain what else is required. The standard job hashes those sources and archived reports but does not compile that separate proof.

## Checking the film

The audit includes [check_film.py](scripts/check_film.py). It checks both the new film (10 chapters and 167 caption cues) and the archived film (16 chapters and 325 cues). For each edition, it compares the complete transcript against both subtitle formats and the HTML, checks caption order and line length, verifies each chapter link and checks that the browser copy has its playback metadata at the beginning. It does not judge the narration or the drawings.

## Companion experiments

The standard audit runs [certify.py](companion/sphere/certify.py) and compares its output with [certificate.json](companion/sphere/certificate.json). This checks rational bounds after the [written geometric reduction](companion/sphere/Proof.md). The sharp rigid fit has a [separate Lean proof](companion/SphereClockMinimax.lean#L206).

The [experimental replay](companion/README.md#reproduce-the-results) uses Python 3.12, NumPy, SymPy and mpmath. It runs independently in the experiments job on GitHub Actions. It checks the symbolic path calculation and compares seeded model results against [walk.json](companion/data/walk.json). Floating-point comparisons allow for roundoff. These results come from simulations.

## Reproducibility and changes

- [SHA256SUMS](SHA256SUMS) covers the proof sources, dependency pins, expected reports, test scripts, simulation inputs and outputs, interactive pages and media in the checkout. The list detects differences from this checkout's recorded files. Authenticate the release separately if that matters to your use case.
- To regenerate the theorem links and checksum list after intentional edits, first inspect and update any changed axiom reports, then run `python3 scripts/verify.py --update-index`. Run the full checks again. This option never rewrites axiom reports or runs Lean.
- When reporting a failure, include the commit, operating system, `lean --version`, command, and first error. Remove personal directory names from any logs you share.
- A successful build verifies the formal implications. Compare their statements with the prose yourself. The narration, mathematical history, diagrams, and explicitly labeled written extensions are outside the proof checker.
