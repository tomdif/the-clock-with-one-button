# What the clock can now read

[Research supplement](../) · [Finite dial](../../Dial.lean) · [Unit interval](ButtonProfile.lean) · [Fixed setting](ButtonDepth.lean) · [Equality and order](ButtonOrder.lean)

**The new object answers an old question in two ways.** On an ordinary finite dial its size counts the places where two buttons agree. In the richer geometry from [The Geometry Behind Numbers](https://github.com/tomdif/the-clock-with-one-button/tree/f672f54d99beedf52b14d05debb010e8246a0609/chain/research), a single equality of subspaces per prime tests whether two buttons could be neighbors. With a chosen depth limit, ordering the readings at one fixed setting also recovers prime powers.

## 1. Start with the clock, without the Gaussian geometry

Let $A$ be a finite additive dial. In $A\times A$ take the horizontal axis, the vertical axis and the diagonal $W$. For these three subgroups the construction in section 2 has upper space $T=A\times A$ and lower space $N=W$.

Let the buttons be two additive maps $f,g$ on $A$. Apply their difference to each coordinate of $T$ and add $N$. What remains is

$$
\frac{A^2}{W+(g-f)(A^2)}\ \simeq\ \frac A{(g-f)A}.
$$

Indeed, subtract the coordinates. The resulting map onto the quotient on the right kills precisely the subgroup in the denominator on the left. By counting fibers on a finite set,

$$
\boxed{\quad\text{size of the quotient}=\#\{x\in A:g(x)=f(x)\}.\quad}
$$

[../../Dial.lean](../../Dial.lean) checks this for **every finite abelian group**. In particular, take the group of slides modulo $p^H$ slides. For winding buttons $a,b$, the count is $\gcd(p^H,|b-a|)=p^{\min(H,v_p(b-a))}$ for distinct windings. This is also the size of their agreement set on the corresponding circle dial. Neither the axes nor the diagonal need a choice of generator in the slide group.

| Gap | 8 marks | 27 marks | 125 marks |
|---|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| 8 | 8 | 1 | 1 |
| 9 | 1 | 9 | 1 |
| 72 | 8 | 9 | 1 |
| 360 | 8 | 9 | 5 |

For 72 and 360, the first two dials agree. On the third dial only the starting point survives for 72, while 360 leaves five places of agreement. The [finite check](check.py) computes the two graphs, their horizontal transfer, the class count and the agreement count independently. It also checks all 2,870 ordered pairs of windings on dials of sizes 1 through 20.

## 2. The same interval in the repo's arithmetic geometry

The existing [incidence experiment](https://github.com/tomdif/the-clock-with-one-button/tree/f672f54d99beedf52b14d05debb010e8246a0609/chain/research/IncidenceReadout) uses the first coin, the second coin and their parity. At a prime $p$ let their lattices at height zero be $X,Y,W$. Set

$$
T=(W+X)\cap(W+Y),\qquad N=W+(X\cap Y).
$$

The previous five-term score at unit gap and zero offset equals $\ell_p(T/N)$ exactly. This is [Button.total](ButtonProfile.lean), using the repo's `Incidence.scoreIsDefect`. The old experiment varies the inputs before taking the intersection. For a gap $n$ at zero setting its numerator is $(W+nX)\cap(W+nY)$ and its denominator is $W+n(X\cap Y)$.

The new experiment **forms the interval once** and applies the gap to its upper endpoint. It reads

$$
C_p(a,b)=\ell_p\!\left(T/(N+(b-a)T)\right)
=L_p\big(v_p(b-a)\big),
\qquad L_p(t)=\ell_p\!\left(T/(N+[t]T)\right).
$$

The equality at unit gap above refers to the *old* score and the total length. The *new* reading at unit gap is zero. The distinction is essential.

### An equality test that never needs to compute a length

Supply the horizontal axis $H_0$, two graph directions $A,B$, and the fixed marks $\operatorname{row}(T),\operatorname{col}(T),\operatorname{row}(N)$. Use the existing operation

$$
\operatorname{transfer}(H_0,A,B,Z,V)
=Z\vee\big[H_0\wedge((A\wedge(H_0\vee V))\vee(B\wedge(H_0\vee V)))\big].
$$

For distinct directions keep just the truth value of

$$
\boxed{
\operatorname{transfer}(H_0,A,B,\operatorname{row}(N),\operatorname{col}(T))
=\operatorname{row}(T).
}
$$

The [existing graph calculation](../IncidenceReadout/GraphCut.lean) makes the left side the horizontal version of $N+(b-a)T$. If $p$ does not divide the difference, the equality holds. If $p$ divides the difference, the new reading with the repo's original scale is at least $27/5000$, as proved below. Equality would give a zero reading. Thus the equality holds at all primes exactly when $|b-a|=1$.

[Button.chain](ButtonOrder.lean) proves the conclusion. It removes the need to find the winners among every other bead at an anchor. The predicate itself uses only joins, meets and equality on the supplied marks. Establishing why it works uses the measured geometry. In particular, the prime channels must still be properly aligned and the fixed marks must be available.

## 3. Reading several prime powers at a single setting

Let $s$ be the common arm length of the coin tripod, with $s=1/20$ in the repo. Denote the old score at unit gap and variable offset by $D(1,k)$. We need two facts about $L_p$.

**Capture of the tail.** For $t\ge0$, $[t]T$ lies in $(W+[t]X)\cap(W+[t]Y)$ because $[t]W\subseteq W$. Also $W+([t]X\cap[t]Y)\subseteq N$. The old reading at $-t$ therefore bounds the part still unmeasured at depth $t$,

$$
D(1,0)-L_p(t)\le D(1,-t).
$$

The repo's [center estimate](../BranchContact/Center.lean) gives $D(1,0)\ge26s/125$. Its [edge inequalities](../BranchContact/Edges.lean) give $D(1,-20s)\le2\,\mathbb E(2sG-20s)_+$ for standard normal $G$. The pointwise inequality $(2sG-20s)_+\le sG^2/20$ follows from $(G-20)^2\ge0$. Thus

$$
L_p(20s)\ge 27s/250.
$$

Taking $s=1/20$ proves $L_p(1)\ge27/5000$ at every prime. This estimate uses the repo's actual scaled coin data.

**Spacing.** Choose any positive integer horizon $H$ and use the repo's [resize theorem](../BranchContact/Scale.lean) once to set $s=125H$. Then $L_p(2500H)\ge13.5H$. The profile is nondecreasing, concave, has $L_p(0)=0$, and increases at most one per unit because $T$ is a one-row lattice. For $0\le t\le H$ put $c(t)=L_p(t+1)-L_p(t)$. Summing decreasing increments gives

$$
13.5H\le L_p(t+2500H)\le t+2500H\,c(t)\le H+2500H\,c(t).
$$

Consequently $c(t)\ge 1/200$ simultaneously at every prime. [Button.coin_steps](ButtonDepth.lean) checks this for the rescaled coin observations. The constants are convenient sufficient values. There is no claim that this is the smallest useful scale.

### What can be erased

At one anchor, every finite exponent $j$ occurs, for example at gap $p^j$. Distinct readings are ordered by the exponent and separated through the chosen horizon. Therefore the number of distinct readings strictly below the observed one, **capped at $H$**, is precisely $\min(H,v_p(b-a))$. This argument uses the whole row or a sample containing the smaller levels. Exact equality and ordering survive a common strictly increasing recalibration of that row. Nothing requires the recalibration to be shared by different primes.

The transfer outputs themselves are nested as the exponent grows, because $N+[j+1]T\subseteq N+[j]T$. The spacing proves these inclusions are strict through the chosen levels. Thus comparing the output subspaces by inclusion also works if only the lattice order survives.

For calibrated values, if each measured error is strictly below $1/800$, a second reading exceeds the first by more than $1/400$ exactly when the second exponent is larger, provided the first true exponent is at most $H$. [Button.robust](ButtonOrder.lean) proves this two-reading statement. An arbitrary nonlinear recalibration preserves exact order but can destroy the numerical margin.

## 4. What this changes about the integer question

There is a direct route from the chain to the finite construction. Its slide group gives the finite dials, the two axes and diagonal give the three marks, and each pair of buttons gives a quotient whose size is exactly the observed agreement count. In the opposite direction the richer geometry supplies an equality test for the same links. This gives an explicit common piece of structure on the two sides.

It leaves a real inverse problem. Matching these agreement counts and reconstructing the integer line do not uniquely specify the continuous-rank geometry, its Gaussian flags or a global shtuka. The finite model has ordinary integer counts. The richer model can have real lengths. What agrees is the arithmetic information they encode.

### The same operation on two kinds of input

Let $\Gamma$ denote the chain's slide group, and $d$ the difference of two distinct button endomorphisms. A particularly small invariant is the finite cyclic group $\Gamma/d\Gamma$. It has size $n=|b-a|$ and is defined before choosing a bead as zero or a direction as positive. On the dial $A=\Gamma/p^H\Gamma$ the quotient in section 1 is canonically

$$
A/dA\ \simeq\ \Gamma/(d\Gamma+p^H\Gamma)
\ \simeq\ (\Gamma/d\Gamma)/p^H(\Gamma/d\Gamma).
$$

On the arithmetic side the new measurement takes $K=T/N$ and returns the length of $K/nK$. Both constructions use the same operation $M\mapsto M/nM$. Algebraically $M/nM\simeq M\otimes_\mathbb Z(\mathbb Z/n\mathbb Z)$. Choosing a generator identifies the gap group with $\mathbb Z/n\mathbb Z$. Reversing the generator has no effect on the quotient sizes or measured lengths.

**Precisely what a fixed numerical instrument remembers.** Once the prime and the marks are fixed, having the calibrated readings for every nonzero integer gap is equivalent to knowing the integer-depth profile $L_p(0),L_p(1),\ldots$. One direction uses the valuation formula. For the converse use gaps $p^j$. Taking second differences recovers the integer length distribution from [the layer formula](Profile.lean). This is a statement about the new instrument, with the inputs supplied.

There is information it cannot see. Consider two full pairs with upper lattice $\mathcal O^2$ and lower lattices $[1/2]\mathcal O\oplus[1/2]\mathcal O$ and $\mathcal O\oplus[1]\mathcal O$. Their real profiles are $2\min(t,1/2)$ and $\min(t,1)$. Both are zero at zero and one at every positive integer. They differ at $t=1/2$. Even perfectly calibrated integer-gap observations therefore cannot determine a general real profile. This counterexample concerns arbitrary lattice pairs. It does not assert that two full Gaussian geometries realize those pairs as their coin marks.
