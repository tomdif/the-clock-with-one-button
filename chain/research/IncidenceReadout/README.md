# What survives when you erase the prime readings?

Imagine a row of unmarked points going on forever in both directions. You can see which points touch. You have no ruler, no preferred starting point, and no arrow telling you which way to count.

**The pattern of neighbors determines a copy of the integer ring. It even determines every prime grouping and the depth at which each one separates a given pair.** The integers here act on movements of the row. Picking one of its points to carry the label 0 is unnecessary.

There are two parts to this finding. The fact that the symmetries of a line encode congruences is elementary. The bridge to the released arithmetic geometry takes more work. A fixed lattice expression there gives a real reading. Keeping just a yes or no for each pair of directions produces precisely such a row. Reconstructing the prime groupings from that row gives back exactly the original distinct yes/no comparisons at each prime. The reconstructed depths predict the locations of the peaks of the original readings.

[Combined theorem](Synthesis.lean#L195) · [Recognition criterion](Synthesis.lean#L178) · [Graph alone](Synthesis.lean#L97) · [Proof log](replay.txt) · [Finite controls](check.py)

## What the comparison measures

Three observers report the first bit of two fair bits, the second bit, and whether the bits differ. Any two reports determine the entire record. Use the [scaled construction](../BranchContact/Scale.lean) to turn them into three fixed marks. At a prime and a setting $k$, they supply two vertical subobjects $X,Y$ and a horizontal one $Z$. The reference axis $H$ is horizontal. The inputs $A,B$ are two graph directions.

Think of $U\vee V$ as the space spanned together and $U\wedge V$ as the part in common. Apply this operation to a vertical mark $V$.

$$
F(V)=Z\vee \bigl(H\wedge ((A\wedge(H\vee V))\vee (B\wedge(H\vee V)))\bigr).
$$

Now compare **what the outputs share** with **the output of what the inputs shared**. Monotonicity always puts the latter inside the former. Our reading is the relative length of that single interval,

$$
\ell\bigl(F(X)\wedge F(Y),\;F(X\wedge Y)\bigr).
$$

The [definition](GraphCut.lean#L11) takes six subobjects and a relative length. It uses no integer labels, subtraction, factorization or prime argument. The ambient lattice, length, available graph directions and markings are supplied. This distinction matters.

In coordinates the direction $A$ consists of pairs $(av,v)$ and $B$ of $(bw,w)$. The horizontal cut enforces $v=-w$. The horizontal output is then $(b-a)w$. This is how a difference enters the measurement without having to be supplied separately. [GraphCut](GraphCut.lean) checks this over a commutative ring in the released submodule formalism.

### Why one interval equals the five earlier readings

Write $n=b-a$ for ordered slopes. In the next formulas identify vertical and horizontal marks with their one-coordinate versions, and put $J_U=Z+nU$, $W=J_{X\cap Y}$. In the two-coordinate space let $B_n$ be the sum of horizontal $Z$, vertical $X$ and the tilted image of $Y$ under $y\mapsto(ny,y)$. Projection to the second coordinate gives $X+Y$. Its kernel is horizontal $W$. The corresponding relative length calculation gives

$$
\operatorname{vol}(B_n)=\operatorname{vol}(X+Y)+\operatorname{vol}(W).
$$

By modularity, $\operatorname{vol}(J_X)+\operatorname{vol}(J_Y)-\operatorname{vol}(J_X+J_Y)=\operatorname{vol}(J_X\cap J_Y)$. Substituting these identities into the [earlier five-term difference](../BranchContact/README.md) leaves exactly

$$
\operatorname{vol}(J_X\cap J_Y)-\operatorname{vol}(W)=\ell(J_X\cap J_Y,W)\ge 0 .
$$

[Gap](Gap.lean) proves the length and volume identities. [Images](Images.lean) and [IntervalScore](IntervalScore.lean) identify the images with the tests used by the local price functional. Swapping the inputs leaves the expression unchanged, so the coefficient in the earlier nonnegative-integer convention is $|b-a|$. This proves nonnegativity at every real offset for the tripod tests, including offsets away from the peak.

## From intervals to one bit per pair

For each prime channel, keep the setting at zero. At an anchor point $x$, mark **every other point tied for the largest reading**. Call the resulting relation $E_i(x,y)$ in channel $i$. Ignore the diagonal. [Ordinal](Ordinal.lean) proves that in the original coordinates

$$
E_i(a,b)\quad\Longleftrightarrow\quad a\not\equiv b\pmod {p_i}.
$$

The earlier shift law makes every unit difference at the prime attain exactly the same peak. All other distinct pairs have a strict deficit at zero. An unknown strictly increasing change of scale can be made separately for every anchor in every channel. Exact ties must be retained.

Keep only the bit $G(x,y)$ recording whether **every** channel marked that pair. For distinct integers, no prime divides their difference exactly when its absolute value is one. So $G$ is an infinite connected simple graph with two neighbors at each point. A common renaming of all points, renaming channels or repeating them has no effect on the result. The channel family in this forward implication must include every prime. Checking only finitely many primes permits arbitrarily large false neighbors on the unbounded line.

There is also a calibrated error guarantee. With the tripod arms scaled to $1/20$, the true interval at a nonnegative integer setting is at least $0.0104$ at the peak and at most $0.005$ elsewhere. Absolute error at most $0.0025$ preserves the strict threshold $0.0077$. Comparing across all those settings for a single pair still finds the unique peak after a common strictly increasing rescaling of its noisy values. This guarantee is separate from the exact tie rule at a single setting. Small independent errors can split exact ties.

## Going backwards from the graph alone

Start again with just an infinite connected undirected simple graph with exactly two neighbors at each point. No channels, prime names or numbering are inputs to this direction. Call a partition *invariant* if every symmetry of the graph preserves the question “are these two points in the same class?” A symmetry can permute whole classes.

1. **All invariant partitions.** [Shadows](Shadows.lean) proves these are exactly the partitions by equal remainder modulo $n$. Modulus 1 puts everyone together. Modulus 0 is the discrete partition separating every distinct pair. In proof coordinates, shifts force the displacements that keep points in the same class to form a subgroup of $\mathbb Z$. Every such subgroup has the form $n\mathbb Z$. Reflections preserve it too. A test names pairs in *different* classes, so test inclusion is precisely divisibility of moduli.
2. **Primes.** An atom is a nonempty invariant test with no smaller nonempty invariant test. These are exactly the prime tests. For example the mod-6 test contains both the mod-2 and the mod-3 tests. Neither of those two contains a simpler nonempty test. The number of classes, equivalently the largest number of pairwise distinguished points, recovers the prime name.
3. **Distance.** For $x\ne y$, take the finest invariant partition that still puts them together. Its number of classes equals their separation. In proof coordinates all eligible moduli divide $|b-a|$ and the largest eligible modulus is $|b-a|$ itself. See [Erasure](Erasure.lean).
4. **Prime powers.** Start with one class. Choose an atom. At each stage take the least strict refinement that has no other atom below it. [Levels](Levels.lean) proves this operation exists and uniquely gives the successive moduli $1,p,p^2,\ldots$. The last level keeping a pair together has index $v_p(|b-a|)$. The [geometric peak theorem](Synthesis.lean#L112) identifies this index with the unique maximum of the original, possibly noisy, sweep.

For points 72 steps apart, the finest partition keeping them together has 72 classes. Along the two-class branch they stay together at 2, 4 and 8 classes, then split at 16. Along the three-class branch they stay together at 3 and 9, then split at 27. Every other branch splits them at its first step. The graph has returned both the size and the exponents.

**What comes back** is the set of distinct prime comparison relations, the integer separations and the peak locations. The graph discards channel multiplicities, names, numerical calibrations, and the detailed real-valued response curves. “One bit” means one bit for **every pair** in an infinite graph. These proofs classify an ideal mathematical object. They do not give a way to evaluate an arbitrary released real functional on a computer.

## Where zero, one and multiplication live

An infinite line has no distinguished point. Translating every point preserves the graph. A preferred arrow would also be reversed by a reflection. We can still ask what operations exist on movements of the line.

* Take the atom family reconstructed above. Consider reversible motions preserving each comparison for which no nonempty proper subset is invariant. Equivalently, moving backwards and forwards visits the entire set. [Alignment](Alignment.lean) shows that there are just the two directions of a single step.
* Take all permutations commuting with every such motion. [Translations](Translations.lean) proves this is exactly the group of translations. A choice of a step $T$ writes each translation uniquely as $T^m$. The group itself required no choice.
* Take the group endomorphisms of those translations. Add two operations by combining their output translations. Multiply operations by composition. Every operation is uniquely $g\mapsto g^n$ for an integer $n$. The canonical unital map from the integers is bijective.

| Ring element | What it does to any translation $g$ |
|---|---|
| $0$ | Returns the motion that leaves all points fixed |
| $1$ | Returns $g$ unchanged |
| $-1$ | Returns the inverse motion |
| $1+1$ | Performs $g$ twice |
| $2\times 3$ | Applies the doubling rule to the tripling rule and returns $g^6$ |

This ring belongs to the graph even when nobody chooses which individual vertex should be called zero. Assigning integers to the vertices themselves still requires a starting point and a direction. An ordered edge is sufficient.

## Which families really fit together?

[Recognition](Synthesis.lean#L178) is a necessary and sufficient test on an infinite vertex set. Form the common graph by requiring every channel to distinguish the pair. The family admits one simultaneous integer numbering with all prime comparisons exactly when

* that graph is simple, undirected, connected and has degree two everywhere, and
* the set of distinct input comparisons is exactly the set of atoms of that graph.

There is a second test if every channel separately is already known to partition the points into a prime number of nonempty classes. The channels share an integer numbering exactly when **one** reversible motion preserves every comparison and reaches the whole set by iteration in both directions. [Cycle](Cycle.lean) and [Alignment](Alignment.lean) prove why the period then has to equal the class count. The [independent-channel theorem](Synthesis.lean#L39) applies this to channels which have been renamed separately.

The [counterexample](Misalignment.lean) exchanges labels 0 and 1 only in the two-class channel. Every individual channel remains correct in isolation. Yet 0 is now adjacent to $2,4,8,16,\ldots$ because each positive power of two differs from the swapped label at 2 and has no odd prime divisor. A point of infinite degree precludes a line. [The same failure](Synthesis.lean#L56) holds for the actual local interval readings after that exchange.

## Evidence and scope

The [end-to-end Lean statement](Synthesis.lean#L195) has no input assumption that the released geometry exists. It obtains a developed object and local realizations via the [earlier existence theorem](../BranchContact/Release.lean#L11), which uses the [reassembled crossing construction](../). The underlying archive already uses integers, primes, matrices and probability. The observation requires the family of all integer graph directions, the reference axis, the specified marks and each local geometry. The theorem recovers information after erasure. It does not derive the input family of directions from an unmarked ambient lattice.

Conversely, the [graph-only result](Synthesis.lean#L97) takes the infinite chain conditions as hypotheses. These conditions already force a graph isomorphic to the two-sided integer line. The claim concerns which further structures are intrinsic to that graph. Many different ambient geometries could have the same graph. No uniqueness theorem for the full Gaussian or shtuka geometry, historical priority claim or attribution of this interpretation to Alpöge follows.

### Reproduction

Run `python3 -B check.py` for the three controls below. The [saved report](replay.txt) contains the 63 axiom reports for the 14 modules here and the output of these finite checks. For the additional dependencies required by the research replay see the [archive notes](../). The [independent chain proof](../../) runs directly in the film repository.

* Compare the interval with the five dimensions for all pairs of endomorphisms of the two-dimensional vector space over the two-element field and all triples of its subspaces. All 32,000 cases agree and 1,440 give a positive interval.
* Scramble the points and channels of a simulated 31-point comparison table. Arbitrary strictly increasing affine scales on the rows leave 30 ordinary edges. The two-class swap adds 2, 4, 8 and 16 as neighbors of 0.
* On a shuffled cycle of length 432, recover the 20 invariant partitions and trace the two branches for a marked pair separated by 72 steps. A finite cycle sees only divisors of its size. This one has sufficient depth to observe the first split on both branches.

These finite checks illustrate the algebra and the reconstruction. They do not evaluate the released Gaussian functionals. The [replay log](replay.txt) records the Lean reports and control outputs.
