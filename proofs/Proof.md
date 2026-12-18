# One doubling map and the arithmetic of clocks

Write $\mathbb T=\mathbb R/\mathbb Z$, $\pi(t)=t\bmod1$, and $d(x,y)=\min_{k\in\mathbb Z}|\tilde x-\tilde y-k|$, measured in turns. Let $D(x)=2x$. Intrinsically one can give a space and one continuous self-map known to be topologically conjugate to this system. That conjugacy assumption is substantive. It does not follow just from having two preimages per point.

## Uniform recovery from one experiment

Let $I$ be any index set. Equip $\mathbb T^I$ with the product topology. For a continuous $f:\mathbb T^I\to\mathbb T$ assume

$$
  d(f(Dx),D(f(x)))\le\eta<\tfrac12\quad\text{for every }x,
$$

where $D$ acts simultaneously on all the inputs. Then there is a **unique** finitely supported integer family $(n_i)$ with

$$
  d\left(f(x),\sum_i n_i x_i\right)\le\eta\quad\text{for every }x.
$$

At zero tolerance this is an exact characterization, including the converse. At positive tolerance the approximating rule has finite support. The observed map itself may use infinitely many inputs. The implication with the same tolerance is one-way in this case.

See [Many.lean](Many.lean), `many_clocks` and `exact_clocks`. Lean quantifies over every index type in its base universe. The one-input version [Doubling.lean](Doubling.lean) includes sharpness.

### Proof

1. Lift $f\circ\pi^I$ continuously to $L:\mathbb R^I\to\mathbb R$, choosing $|L(0)|\le1/2$. The real product is contractible and locally path connected. The continuous difference $L(t+e_i)-L(t)$ is integer valued, hence constant on this connected product. Call it $n_i$.
2. Outside any finite set of coordinates the vectors $e_i$ eventually lie in every neighborhood of zero. Thus $n_i=L(e_i)-L(0)$ tends to zero along the cofinite filter. Once an integer is within $1/2$ of zero it is zero. Only finitely many $n_i$ survive.
3. Set $b(t)=L(t)-\sum n_i t_i$. It is periodic separately in every coordinate. Finite partial sums of the integer parts of $t_i$ converge coordinatewise to the whole integer vector. Continuity gives $b(t)=b(t-\lfloor t\rfloor)$, even for an uncountable product. The maximum absolute value $M$ is attained on the compact unit cube. These steps are checked in [Box.lean](Box.lean).
4. The scalar $r(t)=L(2t)-2L(t)=b(2t)-2b(t)$ stays within $\eta$ of an integer. At zero, $r(0)=-L(0)$ lies in the central interval. Leaving it would require passing a half-integer. The error hypothesis excludes that. Hence $|r(t)|\le\eta$ everywhere. At a maximum of $|b|$, the equation gives $2M\le M+\eta$. This is the reason there is no dimension-dependent loss.
5. For uniqueness, restrict to one coordinate at a time. If an integer $m$ also works there, the continuous difference $L(te_i)-mt$ has circle norm at most $\eta$. Starting at $t=0$ it remains in $[-\eta,\eta]$. Its change from zero to one is the integer $n_i-m$ with absolute value at most $2\eta<1$. Thus $m=n_i$.

For each $0\le\eta<1/2$, the map $x\mapsto x+\eta$ has doubling error exactly $\eta$. Every integer formula takes zero to zero, so no smaller bound works. At $\eta=1/2$ every output passes the experiment and every integer formula is within tolerance. A single observation or even finitely many favorable observations cannot establish a uniform bound without further regularity.

## What is recoverable after erasing the ruler

The doubling map has one fixed point. Call it zero. For an unknown continuous binary operation $B$, require

$$
 B(x,0)=x,\quad B(0,y)=y,\quad B(Dx,Dy)=D(B(x,y)).
$$

The two-input theorem gives $B(x,y)=mx+ny$. Testing each axis forces $m=n=1$. This derives the entire group law. Approximate versions of all three tests with tolerance $\eta<1/2$ force $B$ to be within $\eta$ of addition by the same uniqueness argument on each axis. See [Addition.lean](Addition.lean).

The continuous unary maps commuting with doubling are exactly $x\mapsto nx$ for integers $n$. Pointwise combination using the recovered addition gives their sum. Composition gives their product. No orientation is required to label them since changing both input and output coordinates by reflection leaves each $n$ unchanged. This observation is about continuous operations, not a claim that an arbitrary set with a single map encodes arithmetic.

Any homeomorphism $e$ of the standard circle respecting doubling is an isometry. Indeed, if its doubling discrepancy is at most $\eta<1/2$, the recovered integer is $1$ or $-1$. A lift winding twice or more in either direction would hit two different representatives of the same output before a full turn, violating injectivity. Winding zero here would contradict surjectivity. Thus

$$
 \left|d(e(x),e(y))-d(x,y)\right|\le 2\eta.
$$

In particular the normalized arc metric transported from any conjugacy to the standard doubling system is independent of the chosen conjugacy. One can see why by looking at successive preimages of zero. They mark halves, quarters, eighths and so on. Their circular order gives ever finer equally spaced rulers. [Calibration.lean](Calibration.lean) checks the metric claim including its error bound.

## How a tiny change can move an answer half a turn

For $0<c<1/2$ take

$$
 H_c(t)=t+c\,\operatorname{dist}(2t,\mathbb Z),\qquad h_c(\pi t)=\pi H_c(t).
$$

The added function is $2c$-Lipschitz, so $H_c$ is strictly increasing. Its displacement repeats every half-turn. It fixes zero, preserves opposite points and induces a homeomorphism. Compare two rulers on exactly the same set of points, $d(x,y)$ and $d(h_c x,h_c y)$. Their difference is at most $c$ turns. They are isometric via $h_c$.

Any segment of length at most half a turn remains such a segment in the same orientation. Consequently **every** equality $d(x,y)+d(y,z)=d(x,z)$ has the same truth value for both rulers. [Recalibrate.lean](Recalibrate.lean) and [Betweenness.lean](Betweenness.lean) establish these assertions.

The first ruler makes the integer map $M_n(x)=nx$. The second makes $h_c^{-1}M_m h_c$. If they coincide as functions of the same marked points, then $H_c(nt)-mH_c(t)$ is continuous, integer valued, and zero at zero. Evaluating at one gives $n=m$. At a quarter-turn the bounded, nonnegative displacement would have to equal $nc/2$ at the new position, forcing $0\le n\le1$. Both choices work. This proves [`fragile_maps`](Intersection.lean) for arbitrarily small positive tolerances.

Take $c=10^{-6}$. The old quarter-turn now reads $1/4+1/2{,}000{,}000$. A million times the first reading is $250{,}000$ full turns. A million times the new reading adds one half-turn. Both rulers agree on the zero and half-turn marks. In particular the disagreement is between actual positions, not merely different labels. The reverse operation of dividing into a million is multivalued and is not used here.

More generally let $e(x)=x+\pi b(x)$, with $b$ continuous, $b(0)=0$, $L=\max|b|$. For $|n|\ge1$,

$$
 \min(1/2,(|n|-1)L)
 \ \le\ \max_x d(e(nx),ne(x))\
 \le\ \min(1/2,(|n|+1)L).
$$

At a peak of $|b|$, the real defect $b(nx)-nb(x)$ has absolute value at least $(|n|-1)L$. It starts at zero, so if necessary it reaches exactly a half-turn before wrapping. The triangle inequality gives the upper estimate. [Amplification.lean](Amplification.lean) and [Calibration.lean](Calibration.lean) prove these inequalities and the special case $(|n|-1)c\ge1$ for the example.

## Prior art and what to claim

There is substantial classical machinery here. The [Bohr–van Kampen theorem, discussed by E. A. Gorin](https://www.mathnet.ru/eng/sm3448), supplies the character plus real logarithm decomposition on compact connected groups. [Timorin's Lemma 3.1 and proof](https://www.liverpool.ac.uk/~maryrees/timorin-ext_bndry.pdf#page=16) use a related periodic lift argument for exact commutation in a same-degree setting. There is also a classical literature on [commuting circle endomorphisms](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/abs/commuting-endomorphisms-of-the-circle/3DB14DBA340EF96D19105D17D350FF88).

The error estimate in this package is a short consequence of such a decomposition. The checked proof above constructs the decomposition directly for clock products. The particular uniform bound, the reconstruction from distance comparisons and the simultaneous failure example are precise results to compare against earlier work. This is not an exhaustive novelty review. A formal proof certifies the statement under its assumptions, not priority.
