# Two readings, one angle

[Try the experiments](https://tomdif.github.io/the-clock-with-one-button/companion.html) · [Watch the film](https://tomdif.github.io/the-clock-with-one-button/) · [49 Lean reports](../proofs/INDEX.md#research-companion) · [Recorded data](data/walk.json)

The [extended film](https://tomdif.github.io/the-clock-with-one-button/extended.html) begins with a clock. **What if all we can read are two probabilities?** In a particular model of a particle taking two steps, those readings determine a hand on a circle. We can use the film’s doubling test on that hand. We can also exhibit a different kind of dial on which the same error guarantee fails.

This is a selection from the UnifiedTheory clock calculations. All observations here are generated in mathematical models. A phase measures a position on a circle. Identifying it with elapsed physical time would require additional evidence.

## 1. Two paths give a clock

[Start at 90° and press Reverse.](https://tomdif.github.io/the-clock-with-one-button/companion.html) The first reading stays put. The second drops from its maximum to zero. Here is what the two numbers mean.

| Relative phase | First probability (+Z) | Second probability (−Y) |
|---|---:|---:|
| 0° | 1/16 | 1/32 |
| 90° | 1/32 | 1/16 |
| 180° | 0 | 1/32 |
| 270° | 1/32 | 0 |

The model starts with a particle at the origin. In each step it makes a spin-dependent move along each of the three axes in order $x,y,z$, then picks up a temporal phase. After two steps we look at the site $(0,2,2)$. There are two routes. Both advance twice in $y$ and $z$. One moves right then left in $x$, and the other moves left then right.

This count works on the infinite lattice and on periodic cubes with side three or at least five. **Side four gives a useful failure test.** Moving two places forward or backward then reaches the same point. Eight histories arrive and at zero field both readings are $1/4$, outside the range in the table. The [exact path check](experiments/replay.py) enumerates all 64 sign patterns for each side from two through nine.

Give the two routes unit complex phases $A,B$ and start with spin amplitudes $(a,b)$. The two surviving spin rows, in route order, are $(1,1)/8$ and $(1,-1)/8$. The destination amplitude is

$$
\frac{(a+b)A+(a-b)B}{8}.
$$

Use $(1,0)$ for the first preparation and $(1,-i)/\sqrt{2}$ for the second. Squaring the absolute values gives the recovery rule

$$
z=\overline{B}A=(32p_{+Z}-1)+i(32p_{-Y}-1).
$$

The two readings give the horizontal and vertical coordinates of the same hand. Changing the common phase convention at the endpoints leaves the result unchanged. Squaring every externally controlled scalar link squares $z$. Running the walk for twice as long changes the route count and has no such guarantee.

**What would we need to measure?** These are probabilities estimated across repeated preparations. If each has error at most $e$, the complex error is at most $32\sqrt{2}\,e$. For radius $r<1$, a disk of radius $r$ about a unit point subtends a maximum angular error of $\arcsin r$. A sufficient tolerance for one degree is $e\leq\sin(1^\circ)/(32\sqrt{2})$, about 0.000386 per probability. The simulation uses ideal probabilities without sampling noise.

[Spin and probability identities in Lean](FilmWalkLoop.lean) · [The lattice matrices](experiments/walk.py) · [Recorded controls](data/walk.json)

## 2. Integer balance from imperfect tests

Allow each oriented link $e$ to carry an independently adjustable angle $x_e$ in turns. Let $\mathbb T=\mathbb R/\mathbb Z$, with distance measured along the shorter arc. Suppose the readout $F:\mathbb T^E\to\mathbb T$ is continuous in the product topology and for **every** setting satisfies

$$
d(F(2x),2F(x))\leq\eta,\qquad 0\leq\eta<1/2.
$$

The film’s [many-clock theorem](../proofs/Many.lean#L68) gives a unique integer predictor $\sum_e n_e x_e$ within $\eta$ of $F$ everywhere. Only finitely many $n_e$ are nonzero. For the two routes above, count each link along the first path forward and each along the other backward. The common endpoints cancel.

There is an extra experiment for a network. At a vertex $v$ let $B_{ve}$ be +1 for an incoming edge and −1 for an outgoing edge, adding both for a self-loop. Turn all incident links by $B_{ve}t$ with every other link at zero. Suppose the result follows $q_v t$ within $\eta$ for every $t$, for a specified integer $q_v$. The predictor restricted to this single dial has a unique winding, so

$$
\sum_e B_{ve}n_e=q_v
$$

**exactly**. The errors affect the angle prediction. They leave the integer balance unambiguous. On a finite graph with all endpoints included, summing over vertices gives total charge zero. A set of vertices with nonzero total must have a contributing link crossing its boundary. Finite support by itself places no bound on a link’s distance from the detector.

A related test takes $k$ interchangeable paths. If turning any one path alone produces the same response, all $k$ integer coefficients agree. The winding on the diagonal is then a multiple of $k$. Two interchangeable paths cannot give a continuous, globally calibrated charge-one average satisfying the uniform test. The ordered relative phase in section 1 avoids that requirement.

[Integer balance](PhaseTransport.lean#L23) · [Interchangeable paths](PhaseTransport.lean#L67) · [Cuts](PhaseTransport.lean#L103) · [Two-path obstruction](PhaseTransport.lean#L115)

## 3. How far can the hand move?

Suppose a readout begins by copying input $j$, so $U_0(x)=x_j$, and depends jointly continuously on time and all settings. At every fixed time $t$,

$$
\sup_x d(U_t(x),x_j)\ \leq\ \sup_x d(U_t(2x),2U_t(x)).
$$

**One departure of 17° forces at least 17° of disagreement somewhere in the doubling test at that time.** The two settings can be different. A uniform rotation of the output attains equality.

To see why, restrict the readout to one input circle at a time. Winding is an integer and cannot change along the continuous evolution. If the right side is less than half a turn, every coefficient in that time’s predictor must therefore be the original one. At half a turn the diameter of the circle gives the bound. The test need only pass at the time under discussion. A finite sample alone cannot certify the uniform hypothesis. Windings 1 and 65 agree at every one of 64 equally spaced marks and disagree by 180° at the halfway mark between the first two.

[Winding along time](PhaseTransport.lean#L127) · [Uniform bound](PhaseTransport.lean#L166) · [Exact case](PhaseTransport.lean#L205)

## 4. A dial where one degree no longer suffices

[Fit two marks on a three-sphere.](https://tomdif.github.io/the-clock-with-one-button/companion.html#sphere) On this sphere the button is quaternion squaring. It doubles the angle along a chosen great circle through a pole. A smooth change of the choice of circle can be difficult for this test to see.

For a specific deformation, two points start **93.32336° apart** and finish **86.67664° apart**. Every rigid fit preserves the first distance. At least one point must miss by half the difference. The identity achieves this lower bound over the entire sphere.

| Comparison | Worst error | Evidence |
|---|---:|---|
| Best possible rigid calibration | $\arcsin(4/69)$, about 3.32336° | [Lean theorem](SphereClockMinimax.lean#L206) and [numerical enclosure](sphere/certificate.json) |
| Apply deformation and doubling in opposite orders | About 0.25250530° | [Written geometric reduction](sphere/Proof.md) and [rational arithmetic check](sphere/certify.py) |

The [longer proof](sphere/Proof.md) also explains how a common bound on the local approximation error at the pole recovers a weaker stability estimate. The circle theorem concerns a different space and a different class of comparisons.

### When the detector can imitate a stretch

An arrow can get shorter without changing the direction it points. Keeping only the direction discards a way to tell two models apart. In a qubit model let $u=(x,y,z)$ be a unit Bloch vector and $C=73/65$. Stretch its first coordinate by $C$ and normalize the vector. A detector that sends $u$ to $(x,y/C,z/C)$ produces exactly the same direction after normalization, since the two vectors are proportional. The latter model can lower purity to $4777/5329$.

Keeping the raw readings gives a sharper test. Let $v=C^{1/3}$ and $S=v^4+v^2+1$. The smallest possible worst trace distance to the stretched pure states for a fixed deterministic qubit channel is

$$
\frac{v^2-1}{2\sqrt S}\approx 0.0223213971 .
$$

Four inputs force this error. Take $x=\pm1/\sqrt S$, $y=\pm\sqrt{1-1/S}$ independently and $z=0$. The target first coordinate is $v^2x$. A fixed channel has affine first coordinate $kx+by+cz+t$ with $k\leq1$ from the two axial inputs. Averaging the first-coordinate error against the sign of $x$ cancels the offset and transverse terms. At least one input misses by $(v^2-1)/\sqrt S$ or more. Halving that value gives the discrepancy in the positive-X probability. The channel $(x,y,z)\mapsto(x,y/v,z/v)$ attains the uniform bound.

[Lean proves the bound](WeylChannelMinimax.lean#L161) for squared Euclidean error divided by four using just the affine first-coordinate condition. The interpretation as squared qubit trace distance uses the eigenvalues of the traceless difference of the two density matrices. The physical interpretation and the assumption of a fixed channel remain separate from the formal theorem.

## Reproduce the results

Run from the repository root. Follow the [verification guide](../VERIFY.md) for Lean 4.34.1. The standard-library audit also checks the rational sphere certificate. For the separate simulated experiments use Python 3.12 and the pinned packages.

~~~sh
python3 scripts/verify.py --audit-only
python3.12 -m venv .venv
.venv/bin/python -m pip install -r companion/experiments/requirements.txt
.venv/bin/python -B companion/experiments/replay.py
~~~

The [replay](experiments/replay.py) uses [local matrix and propagation helpers](experiments/controls.py) and compares its output to [walk.json](data/walk.json). It runs exact symbolic checks and a seeded $5^3$ lattice experiment. The 48 fields, eight charges and three link configurations give **1,152 pairs of preparations**. The recorded maximum unit-charge loop error was approximately $1.41\times10^{-15}$. The floating-point comparison uses absolute tolerance $10^{-11}$ and relative tolerance $10^{-10}$ alongside the individual assertions. Run with Python assertions enabled.

Additional controls include 169 integer path pairs, 7,770 triples of stops, four destination bins sensitive to three components of a supplied field, a noncommuting two-color example, 128 trial channels and an ordinary cylinder with circulation. These check examples and failure modes. No finite experiment establishes a universal continuity claim.

| Lean source | Reports | What the statements cover |
|---|---:|---|
| [FilmWalkLoop](FilmWalkLoop.lean) | 12 | Selected spin products, phase extraction and algebraic controls |
| [PhaseTransport](PhaseTransport.lean) | 13 | The bridge to the film, time dependence, a continuous lift and two conditional estimates |
| [SphereClockMinimax](SphereClockMinimax.lean) | 13 | Sharp uniform fit by angle-preserving maps |
| [WeylChannelMinimax](WeylChannelMinimax.lean) | 11 | The affine-coordinate bound, witnesses and attainment |

The companion brings the selected UnifiedTheory modules onto the film’s toolchain. PhaseTransport imports [Many](../proofs/Many.lean) directly. The [theorem index](../proofs/INDEX.md#research-companion) links every report to its statement. The final lifting and circulation lemmas assume their stated hypotheses. No four-manifold theorem, experimental observation or theory of gravity is claimed here.
