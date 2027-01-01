# The Geometry Behind Numbers

**Someone has erased the numbers from an endless string of beads. If all you know is which beads sit next to each other, can you find the primes?**

[![Play The Geometry Behind Numbers, an illustrated film about two lights on a circle and an unlabelled chain](docs/media/geometry/Poster.jpg)](https://tomdif.github.io/the-clock-with-one-button/)

**[Watch the film · 9:36](https://tomdif.github.io/the-clock-with-one-button/)** · [Try the prime dials](https://tomdif.github.io/the-clock-with-one-button/prime-dials.html) · [Read the transcript](docs/media/geometry/Transcript.txt) · [Download HD](https://github.com/tomdif/the-clock-with-one-button/releases/download/v3.0.0/The_Geometry_Behind_Numbers.mp4) · [Always-visible captions](https://github.com/tomdif/the-clock-with-one-button/releases/download/v3.0.0/The_Geometry_Behind_Numbers_Captioned.mp4)

[![Verify proofs](https://github.com/tomdif/the-clock-with-one-button/actions/workflows/verify.yml/badge.svg)](https://github.com/tomdif/the-clock-with-one-button/actions/workflows/verify.yml) · [69 circle modules](proofs/) · [4 companion modules](companion/) · [Chain proof](chain/) · [332 axiom reports](proofs/INDEX.md) · [Verification guide](VERIFY.md)

**Two ways into the story.** [Start with a circle](https://tomdif.github.io/the-clock-with-one-button/#t=30.667) and ask when two lights meet. Or [start with the measurements](https://tomdif.github.io/the-clock-with-one-button/#t=410.208), leave every dial at zero and try to put a scrambled string back together. Both routes lead to the same kind of chain.

[Film files and rebuilding](MEDIA.md) · [The Clock With One Button · 19:28 extended film](https://tomdif.github.io/the-clock-with-one-button/extended.html) · [Two rulers](https://tomdif.github.io/the-clock-with-one-button/two-rulers.html) · [Research companion](https://tomdif.github.io/the-clock-with-one-button/companion.html)

## Did we have to erase numbers first?

**The chain can be given to us without ever having labels.** Assume an infinite connected chain of points, with undirected links, no loops and exactly two distinct neighbours at every point. This is substantial information. It already fixes the shape of the two-sided path. Nothing says which point is zero or which direction is positive.

| What we mark | What follows |
|---|---|
| Nothing | The chain determines integer arithmetic on rules for transforming slides. Every bead can be moved by a symmetry. |
| One bead as zero | The usual successor rules allow one addition and exactly two multiplication tables on the beads. The choice of which neighbour is one distinguishes the tables. |
| Zero and a neighbour as one | Both operations on the beads are fixed. |

**[Try the mirror experiment](https://tomdif.github.io/the-clock-with-one-button/mirror.html)** · [Read the four rules](chain/README.md#one-mark-or-two) · [Lean statement](chain/Chain.lean#L1649)

The film’s reverse experiment starts elsewhere. Its instruments already use integers and primes. It proves that the links can be recovered from aligned comparisons. Whether the entire surrounding geometry is uniquely forced remains open here.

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
* **Recovering the links from measurements.** The final experiment uses three reports about two fair coins to mark a particular arithmetic geometry. Leave every instrument at zero. For each prime and each starting bead, mark every other bead tied for the largest reading. This marks exactly the gaps that the prime does not divide. A pair survives all primes precisely when its distance is one. Keep that single yes or no for each pair and you have the chain.

The last step assumes all primes, a common identification of the beads and exact ties. Changing the scale of each instrument by a strictly increasing function preserves the winners. Swapping two labels on just one instrument can give a bead infinitely many neighbours. The [chain guide](chain/) and the [research supplement](chain/research/IncidenceReadout/) separate the elementary arguments from the extra geometric inputs. A [fixed setting](chain/research/Depth/) also detects adjacency by equality of subspaces and separates prime powers through a chosen depth. The result describes which information survives erasure.

## Follow the film into the proofs

| Time | Question | Formal source |
|---|---|---|
| [00:00](https://tomdif.github.io/the-clock-with-one-button/#t=0) | Which pairs are neighbours? | [The chain](chain/) |
| [00:30](https://tomdif.github.io/the-clock-with-one-button/#t=30.667) | What passes the order test? | [Doubling](proofs/Doubling.lean#L65) · [Calibration](proofs/Calibration.lean#L79) |
| [01:23](https://tomdif.github.io/the-clock-with-one-button/#t=83.625) | Why must the turns be steady? | [Lifting and periodic error](proofs/Winding.lean#L13) · [Argument](proofs/Proof.md) |
| [02:27](https://tomdif.github.io/the-clock-with-one-button/#t=147.958) | How do two buttons give five or six? | [Addition](proofs/Addition.lean#L44) · [Both operations](proofs/Integers.lean#L60) |
| [02:50](https://tomdif.github.io/the-clock-with-one-button/#t=170.917) | How many times do the lights meet? | [Meeting count](chain/Chain.lean#L1414) · [Clock to chain](chain/Chain.lean#L1443) |
| [03:27](https://tomdif.github.io/the-clock-with-one-button/#t=207.542) | Which rule plays the part of zero? | [Slides and their endomorphisms](chain/Chain.lean#L821) |
| [04:16](https://tomdif.github.io/the-clock-with-one-button/#t=256.833) | Why is five different from six? | [Invariant groupings](chain/Chain.lean#L1005) · [Prime tests](chain/research/IncidenceReadout/Erasure.lean) |
| [05:39](https://tomdif.github.io/the-clock-with-one-button/#t=339.542) | Can we tell 72 from 360? | [Distance](chain/Chain.lean#L1174) · [Prime powers](chain/research/IncidenceReadout/Levels.lean) |
| [06:50](https://tomdif.github.io/the-clock-with-one-button/#t=410.208) | Can we recover the links at one setting? | [Reports](chain/research/ClockWitness/Coins.lean) · [Exact ties](chain/research/IncidenceReadout/Ordinal.lean) · [Bad swap](chain/Chain.lean#L870) |
| [08:49](https://tomdif.github.io/the-clock-with-one-button/#t=529.625) | Which conclusions use extra assumptions? | [Chain alone](chain/Chain.lean#L1317) · [Arithmetic inputs](chain/research/) |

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

The repository pins Lean 4.34.1 and a specific Mathlib revision. The replay checks all 332 stored axiom reports in the self-contained build, including 223 from the original film, 60 from the chain and finite dials and 49 from the companion. The separate Lake build checks imports at the individual file boundaries. See [VERIFY.md](VERIFY.md) for exact examples and the offline inventory check. The [simulation guide](companion/README.md#reproduce-the-results) covers the separate numerical experiments.

## Read further

- [Proof guide](proofs/README.md) connects the main results and the parts of the formalization beyond the film.
- [Other routes to the circle](proofs/RoutesToCircle.md) studies dense trajectories and finer and finer round trips.
- [Classification by motions](proofs/Base.md) explains the line and circle alternatives.
- [Portable declarations with explicit axiom reports](proofs/INDEX.md) links each theorem to its source line.
- [Media and site guide](MEDIA.md) explains downloads, captions, the player and how to run the site locally.

The film has original animation, music and sound effects, with synthetic English narration. The public edition is maintained by [tomdif](https://github.com/tomdif).
