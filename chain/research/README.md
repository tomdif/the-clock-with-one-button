# Research supplement for the two-coin experiment

[Back to the film proofs](../) · [One interval and the graph](IncidenceReadout/) · [The five readings and estimates](BranchContact/) · [The three coin reports](ClockWitness/)

The geometry in the last act is a particular construction studied in the analysis of the released arithmetic proofs. We supply three marks, integer graph directions, a reference direction and one local geometry per prime. Our question is which information is retained when we erase the numerical readings. This construction does not identify an author's private definition or settle uniqueness of the ambient object.

The two lines on a sheet are a small linear algebra example. Enlarging two distinct nonvertical lines by the vertical direction makes both fill the plane. Enlarging their intersection only gives a line. In the arithmetic experiment the analogous difference is the relative length of [a particular interval](IncidenceReadout/GraphCut.lean). The resulting function of an integer setting has a unique peak. We prove its **position**, even without an explicit formula for every value. The dials in the player use exact integer arithmetic to show those positions.

The [fixed interval experiment](Depth/) recovers the links using one equality per prime. It compares the arithmetic instrument with the [finite dial theorem](../Dial.lean).

## Independent controls

Run all three Python scripts from the repository root with Python 3.9 or later.

~~~sh
python3 -B chain/research/BranchContact/check.py
python3 -B chain/research/IncidenceReadout/check.py
python3 -B chain/research/Depth/check.py
~~~

These controls include exact finite linear algebra, a scrambled comparison table, a finite cycle and checks of error bounds. They do not evaluate the real-valued geometry. The archived transcripts in these folders record separate proofs made during the analysis. They overlap the portable chain proof, so we do not add their counts to the public build total.

## Additional dependencies for the research proof

This directory preserves the research modules separately from the portable film build. The saved [incidence replay](IncidenceReadout/replay.txt) was made with Lean 4.34.1 and the previously built dependencies. Rechecking the entire geometric construction also requires the matching arithmetic analysis build. The external entry modules are `IntegralSlice13`, `MixedPrice` and `Gaussian05`, their transitive imports, and Mathlib at the revision in the root Lake configuration. The grouped Gaussian construction and third-party arithmetic archive are not distributed in this repository.

With the compiled external dependencies available, set `LEAN_PATH` to their absolute, colon-separated search path including Mathlib. Select Lean with `LEAN_BIN` if needed. Run `bash chain/research/verify.sh` from the repository root. It checks the prerequisite modules used by the incidence proof and its 14 modules in dependency order with warnings as errors, checks printed axioms and runs the incidence controls. It leaves no compiled files in the checkout. A fresh checkout on its own can replay the [self-contained chain proof](../Chain.lean) and all finite controls. Its ordinary verification job does not assume access to the external archive.

The full replay includes the five [depth modules](Depth/) and the dial controls. Use `bash chain/research/verify.sh --depth-only` with the same external build and the compiled `IntervalScore` module and its dependencies on `LEAN_PATH` to replay just this addition. See the [stored output](Depth/replay.txt).
