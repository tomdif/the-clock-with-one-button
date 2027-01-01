# What is left after we erase the clock?

[Watch from 02:50](https://tomdif.github.io/the-clock-with-one-button/#t=170.917) · [Try the prime dials](https://tomdif.github.io/the-clock-with-one-button/prime-dials.html) · [Lean file](Chain.lean) · [57 axiom reports](replay.txt) · [Finite dial](Dial.lean) · [Testing adjacency by equality](research/Depth/) · [Additional research](research/)

Start with one dot for every button that works continuously in either order with doubling. **Keep a link between two distinct dots when their buttons give the same answer at exactly one input.** Throw away the buttons, the clockwise arrow and every label. How much can you still tell?

## How the dots become a chain

The [doubling theorem](../proofs/Doubling.lean#L65) tells us that a button makes a whole number of laps. A button with label 5 overtakes a button with label 2 three times. Their readings coincide when the input is at the top, a third of the way round or two thirds of the way round. The finish and the start count just once.

For any two distinct labels $a,b$, the agreement equation is $(b-a)t=0$ on the circle of turns. The [kernel calculation](../proofs/CircleIntegerGeometry.lean#L882) gives exactly $|b-a|$ solutions, including for negative windings. A single solution means that the labels differ by one. This gives one connected chain, infinite in both directions, with exactly two neighbors per dot.

[All passing buttons](Chain.lean#L1396) · [Meeting count](Chain.lean#L1414) · [Neighbors](Chain.lean#L1431) · [Combined statement](Chain.lean#L1443)

## Where zero and one live

The bare chain has no preferred home. Move it by one step and every link is preserved. There is still a motion that fixes every dot. That motion is the neutral element of the slides.

A machine can take any slide as input and return a slide. Require that applying it to two successive slides gives the same answer as combining their separate outputs. Specify its response to a single step. Everything else follows by repetition and reversal.

* The zero machine cancels every slide.
* The identity machine returns the slide unchanged.
* A doubling machine gives twice the input slide whichever direction we decide to call forward.

Combining the outputs of the two-step and three-step machines gives five steps. Feeding one into the other gives six. This is the ring of endomorphisms of the translation group. The [formal construction](Chain.lean#L821) recovers that group using only the chain's intrinsic comparisons. To put numbers on the **dots themselves**, choose an ordered neighboring pair. The [numbering](Chain.lean#L185) and arithmetic are then fixed.

## One mark or two

[Try the mirror experiment](https://tomdif.github.io/the-clock-with-one-button/mirror.html) · [The exact theorem](Chain.lean#L1649) · [What the film says at 03:27](https://tomdif.github.io/the-clock-with-one-button/#t=207.542)

Start with any infinite connected simple undirected graph where every vertex has exactly two neighbours. The only initial data are points and links. No labels need ever have been present. The proof uses ordinary integers to identify what these assumptions determine.

**A reflection uses three beads and no labels.** Pick outer beads $x,z$. There is a unique symmetry other than the identity that swaps them, even when $x=z$. If the two beads coincide, the symmetry flips the chain about that bead. Apply the symmetry to any third bead $y$. In either direction of counting and with any choice of origin the result has coordinate $x-y+z$. The *point* it identifies is independent of the numbering.

[All symmetries](Chain.lean#L1529) · [Unique reflection](Chain.lean#L1607) · [Three-point formula](Chain.lean#L1616)

**To add, mark zero.** Fold the chain so $x$ and $z$ meet. The bead opposite zero in that fold is $x+z$. This construction needs no choice of a positive direction. A symmetry can move any proposed origin. After an origin is marked, reflection in that bead still exchanges its two neighbours and moves every other bead.

[Addition by reflection](Chain.lean#L1628) · [No preferred zero](Chain.lean#L1677) · [No preferred one](Chain.lean#L1688)

**To multiply, specify how moves combine.** Each bead points to one neighbour. Exactly one endpoint of every link points across that link. Call the resulting step $s$. For operations on the beads, take the following four [successor rules](Chain.lean#L259).

$$
a+0=a,\qquad a+s(b)=s(a+b),\qquad
a\cdot 0=0,\qquad a\cdot s(b)=(a\cdot b)+a.
$$

These are assumptions on compatible arithmetic. With only zero marked, there is exactly one possible addition and exactly two possible multiplications across all such directions. Choosing $s(0)$ fixes the direction everywhere and fixes both operations. The two tables are isomorphic by reflection. This conclusion concerns operations obeying the displayed rules.

| Same physical inputs | Names of the inputs | Sum lands | Product lands |
|---|---|---|---|
| One is on the right | $2,3$ | Five steps right | Six steps right |
| One is on the left | $-2,-3$ | Five steps right | Six steps left |

The example keeps the two input beads fixed, two and three steps to the right of zero. The film’s ring of operations on slides is independent of these choices. Its multiplicative unit is the rule that returns each slide unchanged.

[Direction from one edge](Chain.lean#L1476) · [Operations from one edge](Chain.lean#L1510) · [Complete classification with zero marked](Chain.lean#L1649) · [Arithmetic on slides](Chain.lean#L1317)

## How a prime appears

Paint the chain using groups. When the chain slides or reflects, the question “Do these two dots match?” must always have the same answer as before. Colors can switch names.

If any two distinct dots match, look for the first positive return to a color. Suppose it is six steps away. Sliding shows that every color returns after six steps. A different match with a gap of eight would give one at a gap of two by sliding back six. More generally, division with remainder shows that every matching gap must be a multiple of the first return. The remaining case, where every dot has its own group, is also allowed.

Six groups can be merged into two or three while preserving every existing match. Five groups can only stay as five or collapse to one. The nontrivial groupings that admit no intermediate simplification are exactly the prime ones. The number of groups tells us the prime's name.

[Invariant groupings](Chain.lean#L1005) · [Primes](Chain.lean#L1046) · [Distance from the finest match](Chain.lean#L1174) · [Prime exponents](Chain.lean#L1269)

## The 72-step puzzle

| Distance | Powers of two that match | Powers of three that match | Powers of five that match | Other primes that match |
|---|---|---|---|---|
| 72 | 2, 4, 8 | 3, 9 | None | None |
| 360 | 2, 4, 8 | 3, 9 | 5 | None |
| 77 | None | None | None | 7, 11 |

Each branch stops at its first split. For 72, the last matches give $8\times9=72$. For 360, the extra factor is five. The [interactive experiment](https://tomdif.github.io/the-clock-with-one-button/prime-dials.html) deliberately displays only three branches. Try 77 to see its limit.

## Can we reverse the experiment?

Suppose you get the prime groupings without their names. Link two distinct dots only if **every** report keeps them apart. For a coherent family covering all primes, the survivors are exactly the neighbors. Every larger gap has a prime factor. Recovering the simplest groupings from the resulting chain gives you the original comparisons.

This can fail if the reports have been shuffled independently. Exchange zero and one in just the two-group report. Zero now links to 2, 4, 8, 16 and every higher power of two. Each individual report still looks right. The collection cannot describe a chain.

The [recognition theorem](Chain.lean#L1363) gives two necessary and sufficient tests on an infinite set. The surviving graph must be simple, undirected, connected and two-regular. Its simplest nontrivial comparisons must coincide exactly with the distinct supplied reports. Repeated copies of a report do not matter.

[Swap example](Chain.lean#L870) · [What the graph forces](Chain.lean#L1317)

## Why the final act uses two coins

Ask three people to report the first coin, the second coin and whether the two coins agree. If the first person says heads and the third says the coins differ, the second coin must be tails. Any two reports determine the whole record. In the arithmetic construction the three reports sit at the tips of equal branches with a common midpoint.

The [new film](https://tomdif.github.io/the-clock-with-one-button/#t=410.208) leaves each instrument at zero. Pick one bead and compare it with every other bead. Mark all the ties for the highest reading on each instrument. At prime $p$, a distinct bead is marked exactly when $p$ does not divide the gap. Keeping the marks shared by every instrument leaves the two neighbours. Changing the numerical scale by a strictly increasing function keeps every tie. Independent errors can break ties.

The sheet in the [extended film](https://tomdif.github.io/the-clock-with-one-button/extended.html#t=967.792) illustrates how taking the overlap before enlarging two spaces can give a smaller result than enlarging first. There we compare two marked directions at each prime and vary a whole-number setting. A theorem about that extra overlap places the unique maximum at the number of matches on that prime's branch. For 72 the peak positions are 3 for two, 2 for three and 0 elsewhere.

Keep one answer for **each distinct pair** of directions. Did all primes peak at zero? That recovers precisely the neighbor graph. The graph determines the prime patterns, the integer distances and the peak locations. It discards the numerical scales of the readings. This is an infinite mathematical test using all primes and aligned inputs. A finite experiment can illustrate it.

The [research supplement](research/IncidenceReadout/) gives the exact interval, the estimates, controls and the archived proof. It uses a particular arithmetic construction in which integers, matrices, probability and primes already occur. Whether the full underlying geometry is unique remains unresolved here. We make no claim about another researcher's private definition or motivation.

## Reproduce the checks

From the repository root follow [VERIFY.md](../VERIFY.md). The default build checks the original circle modules, companion and the complete [Chain.lean](Chain.lean) proof with pinned Mathlib. To build just the chain and its imports, run `lake build ChainProof` after fetching the dependency cache. The additional geometric argument has [separate dependency requirements](research/). Its exact finite controls run in the ordinary Python audit.
