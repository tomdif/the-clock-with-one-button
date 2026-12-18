# The integer line from five readings

Three people see the results of two coin tosses. One reports the first coin. Another reports the second. A third reports whether the coins differ. Every pair of reports recovers the entire record. What happens when we put those three ways of seeing the same event onto three integer directions?

**The answer is a test for neighbors.** In the geometry reconstructed from the released proofs, the three pairs together give a different answer from two ways of reading the whole group. Given an integer separation $n>0$, changing the prime changes where the difference becomes large. At setting zero, it is large at every prime exactly when the separation is one.

This lets us erase the numerical labels, the prime names and all the measurements after we have decided which pairs are linked. A single marked step then reconstructs the numbering of the line. With the usual successor rules it fixes addition and multiplication as well.

[Main theorem](Release.lean#L36) · [Definition of the five readings](Readings.lean#L23) · [Robust threshold](Recovery.lean#L46) · [Verification](replay.txt)

## What a winding has to do with it

Take two windings $a,b$ of a circle, represented by $t\mapsto at$ and $t\mapsto bt$ modulo one. Let $n=|b-a|>0$. The two maps coincide exactly on the $n$ equally spaced points with $nt=0$. They coincide on **all** points of a dial of size $p^j$ exactly when $j\le v_p(n)$. On the torus their graphs have directions $(a,1),(b,1)$. Ordering the two slopes and shearing away the first gives $(0,1),(n,1)$. The absolute determinant is $n$.

* For slopes 0 and 8 the last full power-of-two dial has eight marks. The distinguished setting is 3 at the prime 2.
* For slopes 0 and 9 the last full power-of-three dial has nine marks. The distinguished setting is 2 at the prime 3.
* For slopes 8 and 9 there is no common nontrivial dial. Every prime selects setting zero.

The elementary circle calculation and the [earlier two-direction result](../ClockWitness/README.md) explain the input to the test. The new part is why the same exponent can be read from **failure of a scalar identity** using the geometry of the three reports.

## What the theorem does and does not assume

The [existence proof](Release.lean#L10) uses the crossing obstruction and the construction of a Gaussian geometry. It follows the argument of project 11, M14770, line 8 through the reassembled construction in Gaussian05, line 5679. It supplies a full input to the five readings. No geometry is postulated in the theorem `BranchContact.released`. The same readout works in every developed object `v359527` with these marks.

This is a **reconstruction**. The source already has integers, matrices, primes, probability and the real numbers. To form the readings we supply $n$ as a matrix coefficient. The theorem proves what information survives erasure. It neither creates that coefficient from nothing nor provides a procedure to evaluate the five real numbers. The graph theorem below needs only a graph, with its stated hypotheses. Its coordinates take values in the ordinary mathematical integers.

[ULAM.AI, Definition 5.3 and Theorem 5.6](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf) gives context for the geometry reconstructed from the proofs. [Scholze's 14 December edit](https://mathoverflow.net/a/519575) reports that Alpöge told him the shtuka definition was absent from the Lean release. The measurement below is our way of interrogating the released structures. It cannot identify the authors' intended definition or personal motivation. We make no priority claim.

## The five readings

Write $\Delta_p$ for a local functional in the developed geometry. It takes an integer matrix, one observation per column and one real offset per column. The two-toss observations $x,y,z$ give three marked filtrations. There is a fourth mark $u$ coming from the full record at half scale. Their six distances form a tripod with three arms of equal length $s$. We [rescale all four together](Scale.lean) to $s=1/20$. Only $x,y,z$ are fed to the five tests.

For $n>0$ fix a prime $p$ and try setting $k$. Each row of the table denotes one evaluation of $\Delta_p$.

| Name | Columns of the integer matrix | Observations | Offsets |
|---|---|---|---|
| $P_{xy}$ | $1,1$ | $x,y$ | $k,k$ |
| $P_{zy}$ | $1,n$ | $z,y$ | $0,k$ |
| $P_{zx}$ | $1,n$ | $z,x$ | $0,k$ |
| $A_n$ | $1,n,n$ | $z,x,y$ | $0,k,k$ |
| $B_n$ | $(1,0),(0,1),(n,1)$ | $z,x,y$ | $0,k,k$ |

Form the difference
$$
D_{p,n}(k)=P_{xy}+P_{zy}+P_{zx}-A_n-B_n .
$$

### Why a shared real score per observation fails

Suppose instead each observation has a real score. A scalar model adds offsets, maximizes the sum over an independent set of as many columns as there are rows, and subtracts the valuation of the corresponding determinant **inside** the maximization. Put $v=v_p(n)$ and absorb $k-v$ in the scores $X,Y$ of the first two reports. Leave the third score $Z$ unchanged. The three pair answers would be
$$
\max(X,Y)+v,\qquad \max(Y,Z),\qquad \max(Z,X).
$$
The other two would be
$$
\max(X,Y,Z),\qquad \max(X+Y,Y+Z,Z+X)+v.
$$

Sort the three effective scores. Either sum counts the largest twice and the middle once, plus $v$. Hence $D=0$ pointwise. The same holds for any distribution of integrable scores, allowing arbitrary dependence. Even choosing a new distribution for each prime, coefficient and setting cannot help, provided all five readings at that setting use the same distribution. At the distinguished setting at least one expected prediction must miss by $13/6250=0.00208$ or more. The obstruction applies to this rule for assigning prices. It does not rule out every possible representation involving real numbers.

## Why the arithmetic geometry behaves differently

### 1. A whole curve moves by an integer

Put $v=v_p(n)$ and $t=k-v$. [Transport](Transport.lean) and [the price comparison](Change.lean) give the exact identities
$$
 A_n(k)=A_1(t),\qquad B_n(k)=B_1(t)+v,\qquad
 D_{p,n}(k)=D_{p,1}(t).
$$
All equations are at one fixed prime and in one fixed geometry. We have no need to equate the unknown curves at different primes.

For the line, factors of $n$ on the last two columns lower their offsets by $v$. For the plane, apply the output map $\mathrm{diag}(1,n)$. The columns become $(1,0),n(0,1),n(1,1)$. The same two shifts now apply. This output transformation changes the absolute price, but preserves differences of prices. Indeed $\mathrm{diag}(n,1)$ reverses it up to a common scalar, which preserves relative lengths. Comparing against the identity at zero offsets recovers the correction $v$. The first pair pays an extra $v$ and the two other pairs shift by $v$. The corrections cancel.

### 2. Two matrix comparisons force a gap at zero

For a standard real Gaussian $G$ put $C(d,t)=\mathbb E\max(dG-t,0)$. The [pair formula](Readings.lean) is $t+C(d,t)$ for marks at distance $d$ with offsets $0,t$. Write $P=C(2s,0)$. At $n=1,k=0$, each leaf pair costs $P$.

For any real $q$, the three pairs $(x,u),(y,u),(z,u)$ at offsets $0,q$ have total price $3(q+C(s,q))$. Combine them as a block diagonal matrix. For the first comparison replace the three output axes by $(0,0,1),(1,0,1),(0,1,1)$. Subtract the first copy of $u$ from each of the other copies. This leaves two independent copies of $u$ above the one-row test. In the second comparison send the axes to $(0,0,1),(1,1,1),(0,1,0)$. Subtract the first and third copies of $u$ from the second. This leaves one copy of $u$ above the two-row test. Both transformations of the output are unimodular. The column operations only combine identical labels at identical offsets.

The local comparison and block-triangular inequalities now give
$$
 2q+A_1(0)\le 3(q+C(s,q)),\qquad
 q+B_1(0)\le 3(q+C(s,q)).
$$
Use $q=2s/5$ for the first and its negative for the second. Since $C(s,-q)=q+C(s,q)$, this implies
$$
 D_{p,1}(0)\ge 3P-2q-6C(s,q)\ge 26s/125 .
$$
The [last estimate](../ClockWitness/Normal.lean) uses a rational bound on the Gaussian density. The [two explicit matrix comparisons](Center.lean) turn it into a statement about actual three-observation tests. No numerical integration enters the proof.

### 3. Every other whole-number setting falls below the cutoff

At $n=1$ the three pair prices sum to $P+t+2(t+C(2s,t))$. For $t\ge1$, keep the two raised columns. They give $A_1(t)\ge P+t$ and $B_1(t)\ge2t$. For $t\le-1$, keep the singleton for $A_1(t)\ge0$ and use block triangularity for $B_1(t)\ge P+t$. Thus
$$
 D_{p,1}(t)\le 2C(2s,|t|)\le 2s^2\quad (|t|\ge1).
$$
The last inequality follows by integrating $\max(2sG-|t|,0)\le s^2 G^2$, itself a consequence of $(sG-1)^2\ge0$. This is an upper bound, with no assertion that the difference is nonnegative at every offset. See [Edges.lean](Edges.lean) and [Cutoff.lean](Cutoff.lean).

### 4. A decision with room for error

At $s=1/20$ the resulting bounds are

| Setting | Exact difference | With errors up to 0.0005 on each of five readings |
|---|---:|---:|
| $k=v_p(n)$ | at least 0.0104 | at least 0.0079 |
| Other nonnegative integer $k$ | at most 0.0050 | at most 0.0075 |

[The strict cutoff 0.0077](Recovery.lean#L36) separates them even under worst-case simultaneous errors. The threshold and the scale are convenient choices. We have not optimized either.

The [identification theorem](Recovery.lean#L58) permits the same noisy table to be compared with two different geometries, two different tripods of this scale and two positive integers. If both fits meet the stated error budgets, the integers agree. Reading the unique passing setting for each prime recovers the factorization. The last inference is ordinary unique factorization. For example the peak locations for 72 are 3 at 2, 2 at 3, and 0 at all other primes.

## How much can we erase?

Use only the zero setting, once for each pair of distinct slopes and each prime. Link a pair exactly when every prime passes. This is one bit of retained information per pair.
$$
  \text{linked}(a,b)\quad\Longleftrightarrow\quad
  \text{no prime divides }|b-a|\quad\Longleftrightarrow\quad |b-a|=1.
$$
For separations bounded by $N$ it suffices to test primes up to $N$. On an unbounded line no fixed finite collection suffices. An omitted prime gives a false neighbor at exactly that separation.

[IntegerLine.lean](IntegerLine.lean) proves a separate statement for an arbitrary set. An infinite connected undirected simple graph with exactly two neighbors at every vertex admits an integer numbering once we choose an ordered adjacent pair for 0 and 1. Walk forward without reversing, then backward from the chosen edge. A return would either trap the walk in a finite component or force a shorter return. Connectedness makes the walk exhaustive. Every step is determined, so the numbering is unique. The **graph itself** still allows translations and reversal before we choose the edge.

Write $S$ for the resulting successor, and $o$ for the origin. [Recursion.lean](Recursion.lean) verifies existence and uniqueness under four explicit rules
$$
 x+o=x,\qquad x+S(y)=S(x+y),\qquad
 x\cdot o=o,\qquad x\cdot S(y)=x\cdot y+x.
$$
These determine the negative arguments as well. [Neighbors.lean](Neighbors.lean) and [Release.lean](Release.lean) put the two arguments together on the slope set. In particular a completely different compatible numbering cannot change the arithmetic once the edge is fixed.

The conclusion concerns the integer line visible through these readings. Distinct ambient models, if they exist, would all pass this same test. The calculation does not settle uniqueness of the dense geometry.

## Verification

Run the exact controls with `python3 -B check.py`. [The original proof log](replay.txt) includes these results. [Dependency notes](../) explain the separate research environment.
