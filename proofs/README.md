# A guide to the formalization

[Film](https://tomdif.github.io/the-clock-with-one-button/) · [Project](../README.md) · [Theorem index](INDEX.md) · [Run the checks](../VERIFY.md)

The source files in this directory constitute the OrbitCore development for the original film, *The Clock With One Button*. The new film, [The Geometry Behind Numbers](https://tomdif.github.io/the-clock-with-one-button/), draws on the same results and the [chain proofs](../chain/). Work through the three questions below in any order. The two starting points are independent. In the first, a topological circle and its standard doubling action are given. In the second, distance comparisons identify the space. The third explains how their answers fit together.

## 1. What does the doubling experiment identify?

[Winding](Winding.lean) unwraps a continuous circle map to a real function. A complete turn changes the lift by a constant integer. [Doubling](Doubling.lean) shows that if the rule passes the comparison at every setting, its entire output is determined by this integer. The same argument handles a uniform error strictly below half a turn. The half-turn cutoff and the error coefficient are both sharp.

[Box](Box.lean) and [Many](Many.lean) handle products, including infinite products. The product topology matters. A neighborhood of zero can restrict only finitely many coordinates. Vary any one other coordinate freely and its integer winding must vanish. [Addition](Addition.lean) applies the result to two inputs with a neutral point, including the case of imperfect tests. [Read the proof with all quantifiers](Proof.md).

[Recalibrate](Recalibrate.lean), [Betweenness](Betweenness.lean) and [Intersection](Intersection.lean) give a family of changes of ruler. All no-detour judgments survive, but the only common integer maps on the same marked points are zero and the identity. [Amplification](Amplification.lean) bounds the accumulated discrepancy. [Calibration](Calibration.lean) proves that a homeomorphism commuting with doubling is an isometry in the standard arc metric. Allowing uniform error $\eta<1/2$ gives a distance distortion bound $2\eta$.

## 2. Which distance measurements identify a circle?

Read [the geometric argument](Geometry.md) and the definitions of [opposites and incompatibility](Minimum.lean). The main statement [circle_test](Synthesis.lean#L37) requires the opposite property at every point, the three-stop test at one point, connectedness and at least two points. The conclusion is a similarity to a shorter-arc circle. Different choices of units, origins and directions are possible.

The version for measurements with error has stronger input requirements. [Stops](Stops.lean) includes a route test from every start. [Coverage](Coverage.lean) proves the connected-space bound. [Trail](Trail.lean), [Certificate](Certificate.lean) and [Sample](Sample.lean) describe the finite-data guarantee and converse. A correspondence of distortion at most $156\epsilon$ is a bound on paired distances using the stated route slack and chain hypothesis. Unmeasured points remain unconstrained.

## 3. How do motions give arithmetic?

A **shift** is a continuous self-map that moves each point the same distance. On a circle these are rotations. A **rule** acts on shifts continuously and respects their composition. See [Motions](Motions.lean), [Integers](Integers.lean) and [Return](Return.lean). The development expresses arithmetic through observable relations. For example, the shifts a rule sends to the identity form its kernel. For a nonzero integer label the kernel size is its absolute value. Inclusion of kernels recovers divisibility. [Observations](Observations.lean) also recovers order using the four-square theorem.

A different test permits an arbitrary function on shifts but requires it to commute with *every* algebraic endomorphism, even discontinuous ones. [Center](Center.lean) and [Natural](Natural.lean) prove that this selects the same rules. [Synthesis](Synthesis.lean#L72) starts from the distance assumptions and concludes that the arithmetic labeling is unique. [one_operation](Addition.lean#L54) links the all-endomorphisms test on the circle to continuity and the single doubling test.

## From clocks to phase measurements

The [companion](../companion/README.md) adds four modules. [PhaseTransport](../companion/PhaseTransport.lean#L23) imports the film’s many-clock theorem to obtain integer balance and [a bound for a continuously evolving phase](../companion/PhaseTransport.lean#L166). The other modules check a [two-route signal](../companion/FilmWalkLoop.lean), a [sharp rigid fit on a sphere](../companion/SphereClockMinimax.lean#L206) and the [error of an affine detector model](../companion/WeylChannelMinimax.lean#L161). The original 69 film modules have no dependency on these extensions.

## More than the film covers

| Topic | Where to look |
|---|---|
| Alternative hypotheses using constant-displacement maps, classification as a line or a circle, and strict triangles | [Classification guide](Base.md), [Branches](Branches.lean), [Line](Line.lean), [Half](Half.lean), [Test](Test.lean) |
| A dense orbit with additive labels, or arbitrarily fine round trips | [Other routes](RoutesToCircle.md), [Explorer](Explorer.lean), [Criterion](Criterion.lean) |
| Different distance functions yielding the same arithmetic, and recovering distances through fine chains | [Limits](Limits.md), [Separation](Separation.lean), [Lengths](Lengths.lean) |
| Endomorphisms, continuity on torsion points, exact stretching, kernels and prime powers | [CircleIntegerGeometry](CircleIntegerGeometry.lean#L439) |
| Fixed points, primitive cycles, the prime-period count and crossing words | [Fixed points](CircleIntegerGeometry.lean#L1241), [prime periods](CircleIntegerGeometry.lean#L1520), [crossing words](CircleIntegerGeometry.lean#L1830) |

For example, for $a\ge2$ and a prime $p$, multiplying by $a$ on the circle gives $(a^p-a)/p$ primitive orbits of length $p$. For the two alphabets of sizes $a,b$, words using both alphabets give $ab$ rotation classes at length two and $ab(a+b)$ at length three. The fixed-point and orbit formulas explain the connection to Witt ghost and necklace coordinates. These scalar identities do not constitute a construction of an entire Witt geometry.

The bounded-cost extension in [Other routes](RoutesToCircle.md) and the inverse-limit example in [Limits](Limits.md) are written arguments. The [index](INDEX.md) separates the Lean declarations with explicit axiom reports from mathematical commentary.
