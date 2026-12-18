# The Clock With One Button

**Erase every number from a clock. Keep one hand and a button that doubles its position. How much arithmetic can we get back?**

[![Watch The Clock With One Button, an illustrated film about the circle and the integers](docs/media/Poster.jpg)](https://tomdif.github.io/the-clock-with-one-button/)

**[Watch the film · 10:34](https://tomdif.github.io/the-clock-with-one-button/)** · [Try the two rulers](https://tomdif.github.io/the-clock-with-one-button/two-rulers.html) · [Try the companion](https://tomdif.github.io/the-clock-with-one-button/companion.html) · [Read the transcript](docs/media/Transcript.txt) · [Download the film](https://github.com/tomdif/the-clock-with-one-button/releases/tag/v1.0.0)

[![Verify proofs](https://github.com/tomdif/the-clock-with-one-button/actions/workflows/verify.yml/badge.svg)](https://github.com/tomdif/the-clock-with-one-button/actions/workflows/verify.yml) · [69 film modules](proofs/) · [4 companion modules](companion/) · [272 theorem reports](proofs/INDEX.md) · [Verification guide](VERIFY.md)

## Try this first

Start five minutes past the top. Double, then triple. You land at thirty. Reverse the order and you still land at thirty. That works everywhere on the clock.

Now replace the triple button with “move ahead five minutes.” Doubling first gives fifteen. Moving first gives twenty. This time the order matters.

Imagine trying **every continuous button** for which the order never matters. On the standard clock, exactly one survives for each integer. A button can wind the hand twice, three times, a hundred times backwards, or hold it at zero. Once you know the signed lap count, you know what it does at every point.

What if the output speeds up and slows down? Unroll the circle onto a strip of paper. The difference between the output and a steady hand with the same lap count repeats every lap. It has a largest size. Passing the doubling test would double that largest difference somewhere. The only possibility is zero. [The proof](proofs/Proof.md) explains why an extra lap cannot hide in the comparison.

## How the operations appear

The first button has exactly one fixed point. Call it zero. Give a machine two input hands. Require continuity, agreement with simultaneous doubling, and one more condition. When either hand is at zero, the machine must return the other hand unchanged. These requirements force ordinary addition around the circle. Associativity and commutativity follow.

| What we do with the hands | What happens to the integers |
|---|---|
| Keep the output at home | Zero |
| Follow the input once | One |
| Reverse direction | Negation |
| Combine the outputs of the double and triple buttons by clock addition | $2+3=5$ |
| Feed the double button into the triple button | $2\times3=6$ |
| Count the positions a nonzero winding sends home | Absolute value |
| Check whether every position sent home by one winding is also sent home by another | Divisibility |

This gives the whole ring of integers with a unique labeling preserving both operations. Repeatedly pressing the original button alone gives powers of two. The other integers arise by classifying **all** continuous rules compatible with that button.

## What is proved

**One button.** In turns, let $\mathbb T=\mathbb R/\mathbb Z$ and $D(x)=2x$. A continuous rule on a product of clocks commutes with simultaneous doubling exactly when it has the form

$$
f(x)=\sum_{i\in I} n_i x_i,\qquad n_i\in\mathbb Z,\qquad \#\{i:n_i\ne 0\}<\infty .
$$

The family of coefficients is unique. This holds for arbitrary index sets with the product topology. The exact classification needs only the topology and the specified doubling action. Having two predecessors per point alone is insufficient.

**The sharp error bound.** Measure error by shorter arcs. If the two orders disagree by at most $\eta$ turns at every setting, with $0\le\eta<1/2$, a unique integer formula stays within $\eta$ turns of the output everywhere. A one-degree error permits one degree in the prediction, however many hands there are. A constant offset attains equality. At 180° the comparison has no force. Only the predictor must have finite support when the error is positive.

**Recognizing the circle.** Start with a connected metric space containing at least two points. For every start, require an opposite destination such that visiting any single point on the way adds no distance. At just **one** start, require that among any three stops there are two that can both be visited in some order without adding distance. These conditions characterize the whole shorter-arc circle up to scale. The statements use distances alone. No shortest paths or group operations are assumed. [Geometry and proof](proofs/Geometry.md)

**What the ruler matters for.** Two rulers can agree on opposites and on every judgment of which point is between two others. A shift of half a millionth of a turn at one quarter can still put the answers to a million-fold winding at opposite ends. By contrast, a homeomorphism preserving the exact doubling action preserves normalized arc distance. [Interactive example](https://tomdif.github.io/the-clock-with-one-button/two-rulers.html) · [Limits of reconstruction](proofs/Limits.md)

## Follow the film into the proofs

The chapter times open the player at the corresponding scene. The source links open the relevant definitions and proofs. The opening examples are illustrations.

| Time | Question | Formal source |
|---|---|---|
| [00:00](https://tomdif.github.io/the-clock-with-one-button/) | What can one clock tell us? | [Overview of the implications](proofs/Synthesis.lean#L72) |
| [00:21](https://tomdif.github.io/the-clock-with-one-button/#t=21.375) | What does doubling preserve? | [The normalized ruler](proofs/Calibration.lean#L79) |
| [01:45](https://tomdif.github.io/the-clock-with-one-button/#t=105.375) | Does order matter? | [Exact test](proofs/Doubling.lean#L65) |
| [02:31](https://tomdif.github.io/the-clock-with-one-button/#t=151.458) | Why whole turns? | [Lifting and periodic error](proofs/Winding.lean#L13) |
| [04:12](https://tomdif.github.io/the-clock-with-one-button/#t=252.833) | How do we add and multiply? | [Addition](proofs/Addition.lean#L44) · [Both operations](proofs/Integers.lean#L60) |
| [05:33](https://tomdif.github.io/the-clock-with-one-button/#t=333.5) | What if the test is imperfect? | [Many hands](proofs/Many.lean#L68) · [Sharpness](proofs/Doubling.lean#L76) |
| [06:57](https://tomdif.github.io/the-clock-with-one-button/#t=417.75) | Can almost identical rulers disagree? | [Shared maps](proofs/Intersection.lean#L60) · [Error amplification](proofs/Amplification.lean) |
| [08:05](https://tomdif.github.io/the-clock-with-one-button/#t=485.125) | Why a circle? | [Three stops](proofs/Minimum.lean#L44) · [Converse](proofs/Synthesis.lean#L37) |
| [09:43](https://tomdif.github.io/the-clock-with-one-button/#t=583.375) | What follows from the assumptions? | [Arithmetic from geometry](proofs/Synthesis.lean#L72) · [One operation](proofs/Addition.lean#L54) |

## After the film

**[Try two readings, one angle](https://tomdif.github.io/the-clock-with-one-button/companion.html)**. In a simulated walk, two different paths to one destination interfere. One probability reading cannot tell 90° from 270°. Take the second reading and you can tell which way the hand points.

The [research companion](companion/README.md) follows that hand through a network. It shows how imperfect angle tests can force exact integer balance. It also gives a test for a device that starts by copying an input hand and changes continuously with time and the settings. If the output later departs from that input by 17° at one setting, the doubling comparison must fail by at least 17° somewhere at that time.

Finally, [try fitting two marks on a three-sphere](https://tomdif.github.io/the-clock-with-one-button/companion.html#sphere). A smooth deformation passes every spherical doubling comparison within 0.253°, yet every rigid fit misses by at least 3.323° somewhere. [The calculation](companion/sphere/Proof.md) explains why the space matters.

## How far does the conclusion go?

The proofs reconstruct arithmetic **within specified systems**. They use ordinary mathematics, including real distances, topology and a pre-existing definition of the integers to identify the resulting ring. The choices of assumptions remain visible. A globe passes the opposite test but fails the three-stop test. Other spaces can give the same integer operations. No conclusion about a unique physical origin of numbers follows.

The circle endomorphism ring is classical. The exact doubling result also follows from earlier rigidity theory. This project brings those ideas together with quantitative estimates, a geometric recognition test, explicit counterexamples and a Lean formalization. We make no claim of historical priority. [Prior work and scope](RELATED.md)

## Verify the project

With Python 3.9+, Git and [elan](https://github.com/leanprover/elan) installed, run these commands from a checkout.

~~~sh
python3 scripts/verify.py --cache
python3 scripts/verify.py
lake build
~~~

The repository pins Lean 4.34.1 and a specific Mathlib revision. The replay checks all 272 stored axiom reports, including 223 from the film and 49 from the companion. The separate Lake build checks imports at the individual file boundaries. See [VERIFY.md](VERIFY.md) for exact examples and the offline inventory check. The [simulation guide](companion/README.md#reproduce-the-results) covers the separate numerical experiments.

## Read further

- [Proof guide](proofs/README.md) connects the main results and the parts of the formalization beyond the film.
- [Other routes to the circle](proofs/RoutesToCircle.md) studies dense trajectories and finer and finer round trips.
- [Classification by motions](proofs/Base.md) explains the line and circle alternatives.
- [All formal declarations with explicit axiom reports](proofs/INDEX.md) links each theorem to its source line.
- [Media and site guide](MEDIA.md) explains downloads, captions, the player and how to run the site locally.

The film has original animation, music and sound effects, with synthetic English narration. The public edition is maintained by [tomdif](https://github.com/tomdif).
