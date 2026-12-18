# The Clock With One Button

**Erase every number from a clock. Keep one hand and a button that doubles its position. Can we recover the integers? And if we erase the clock as well, can we still find the primes?**

[![Watch The Clock With One Button, an illustrated film about the circle and the integers](docs/media/Poster.jpg)](https://tomdif.github.io/the-clock-with-one-button/)

**[Watch the film · 19:28](https://tomdif.github.io/the-clock-with-one-button/)** · [Try the two rulers](https://tomdif.github.io/the-clock-with-one-button/two-rulers.html) · [Try the companion](https://tomdif.github.io/the-clock-with-one-button/companion.html) · [Read the transcript](docs/media/Transcript.txt) · [Download the film](https://github.com/tomdif/the-clock-with-one-button/releases/tag/v2.0.0)

[![Verify proofs](https://github.com/tomdif/the-clock-with-one-button/actions/workflows/verify.yml/badge.svg)](https://github.com/tomdif/the-clock-with-one-button/actions/workflows/verify.yml) · [69 circle modules](proofs/) · [4 companion modules](companion/) · [Chain proof](chain/) · [320 axiom reports](proofs/INDEX.md) · [Verification guide](VERIFY.md)

**Already saw the original film?** [Start at 09:58](https://tomdif.github.io/the-clock-with-one-button/#t=598.583). The second half turns buttons into an unnumbered chain, finds the primes, tests a gap of 72 steps and returns to the question of what a richer geometry remembers. [Try the prime dials](https://tomdif.github.io/the-clock-with-one-button/prime-dials.html) · [Chapters, credits and production files](MEDIA.md)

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

## Take away the clock

Give each passing button a dot. Two different buttons make the same prediction at exactly as many inputs as the gap between their lap counts. Join just the pairs that agree at one input. Erase all the labels. The result is a two-sided chain.

* **Arithmetic without a preferred zero.** A rule that respects the composition of slides on the chain multiplies every slide by a fixed integer. Combining the outputs of two such rules adds their multipliers. Composing the rules multiplies them.
* **Primes from the links.** Group the dots so sliding or reversing the chain preserves which pairs match. The simplest nontrivial groupings have prime numbers of classes. Keep refining one branch. For a gap of 72 steps, the two dots match at 2, 4 and 8, then split at 16. On the next branch they match at 3 and 9, then split at 27. All other prime branches split immediately. The distance is 8 × 9.
* **The richer comparison.** In the final chapter sequence, three reports about two fair coins provide marks in a particular arithmetic construction. The chain predicts the unique maximizing setting at each prime. With aligned observations at every prime, keeping one yes or no **per distinct pair** suffices to recover the links. Relative heights and the uniqueness of the entire ambient geometry are separate questions.

The [chain guide](chain/) explains the hypotheses, the scrambled-label counterexample and the direct Lean proof linking the original button experiment to the chain. The [research supplement](chain/research/) explains the final comparison and its additional dependencies. Integers and primes already occur in that construction. These results describe what survives erasure.

## Follow the film into the proofs

The chapter times open the player at the corresponding scene. The source links open the relevant definitions and proofs. The opening examples are illustrations.

| Time | Question | Formal source |
|---|---|---|
| [00:00](https://tomdif.github.io/the-clock-with-one-button/) | What can one clock tell us? | [Overview of the implications](proofs/Synthesis.lean#L72) |
| [00:23](https://tomdif.github.io/the-clock-with-one-button/#t=23.167) | What does doubling preserve? | [The normalized ruler](proofs/Calibration.lean#L79) |
| [01:47](https://tomdif.github.io/the-clock-with-one-button/#t=107.167) | Does order matter? | [Exact test](proofs/Doubling.lean#L65) |
| [02:33](https://tomdif.github.io/the-clock-with-one-button/#t=153.25) | Why whole turns? | [Lifting and periodic error](proofs/Winding.lean#L13) |
| [04:14](https://tomdif.github.io/the-clock-with-one-button/#t=254.625) | How do we add and multiply? | [Addition](proofs/Addition.lean#L44) · [Both operations](proofs/Integers.lean#L60) |
| [05:35](https://tomdif.github.io/the-clock-with-one-button/#t=335.292) | What if the test is imperfect? | [Many hands](proofs/Many.lean#L68) · [Sharpness](proofs/Doubling.lean#L76) |
| [06:59](https://tomdif.github.io/the-clock-with-one-button/#t=419.542) | Can almost identical rulers disagree? | [Shared maps](proofs/Intersection.lean#L60) · [Error amplification](proofs/Amplification.lean) |
| [08:06](https://tomdif.github.io/the-clock-with-one-button/#t=486.917) | Why a circle? | [Three stops](proofs/Minimum.lean#L44) · [Converse](proofs/Synthesis.lean#L37) |
| [09:58](https://tomdif.github.io/the-clock-with-one-button/#t=598.583) | When are buttons neighbors? | [Meeting count](chain/Chain.lean#L1414) · [Arithmetic of the chain](chain/Chain.lean#L1443) |
| [11:07](https://tomdif.github.io/the-clock-with-one-button/#t=667.917) | Where is zero on an unmarked chain? | [Translation group and its ring](chain/Chain.lean#L821) |
| [12:14](https://tomdif.github.io/the-clock-with-one-button/#t=734.25) | How do primes appear? | [Invariant groupings](chain/Chain.lean#L1005) · [Prime patterns](chain/Chain.lean#L1046) |
| [13:35](https://tomdif.github.io/the-clock-with-one-button/#t=815.167) | How can we measure 72 steps? | [Distance](chain/Chain.lean#L1174) · [Prime exponents](chain/Chain.lean#L1269) |
| [14:52](https://tomdif.github.io/the-clock-with-one-button/#t=892.833) | When do the reports fit? | [One bad swap](chain/Chain.lean#L870) · [Recognition](chain/Chain.lean#L1363) |
| [16:07](https://tomdif.github.io/the-clock-with-one-button/#t=967.792) | Does the order of overlap and enlargement matter? | [The interval](chain/research/IncidenceReadout/) |
| [16:56](https://tomdif.github.io/the-clock-with-one-button/#t=1016.042) | What do two coin tosses measure? | [The marks](chain/research/ClockWitness/Coins.lean) · [Peak comparison](chain/research/IncidenceReadout/Synthesis.lean#L112) |
| [18:25](https://tomdif.github.io/the-clock-with-one-button/#t=1105.75) | How much does the chain force? | [Graph alone](chain/Chain.lean#L1317) · [Research assumptions](chain/research/) |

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

The repository pins Lean 4.34.1 and a specific Mathlib revision. The replay checks all 320 stored axiom reports in the self-contained build, including 223 from the original film, 48 from the chain and 49 from the companion. The separate Lake build checks imports at the individual file boundaries. See [VERIFY.md](VERIFY.md) for exact examples and the offline inventory check. The [simulation guide](companion/README.md#reproduce-the-results) covers the separate numerical experiments.

## Read further

- [Proof guide](proofs/README.md) connects the main results and the parts of the formalization beyond the film.
- [Other routes to the circle](proofs/RoutesToCircle.md) studies dense trajectories and finer and finer round trips.
- [Classification by motions](proofs/Base.md) explains the line and circle alternatives.
- [Portable declarations with explicit axiom reports](proofs/INDEX.md) links each theorem to its source line.
- [Media and site guide](MEDIA.md) explains downloads, captions, the player and how to run the site locally.

The film has original animation, music and sound effects, with synthetic English narration. The public edition is maintained by [tomdif](https://github.com/tomdif).
