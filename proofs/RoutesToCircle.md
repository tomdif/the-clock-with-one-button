# Other ways to recognize the same geometry

These results use alternative starting assumptions. They do not rely on the five-location criterion.

## A single trajectory

A shift is any continuous self-map moving every point the same distance. A rule is a continuous function on shifts, in the pointwise topology, respecting every composition of shifts that is a shift. Say two rules add to a third if at each input the first two output moves compose to the third.

On a nontrivial complete geodesic space the following together are equivalent to being a metric circle up to scale.

* Some shift has a dense two-sided orbit.
* The rules have a bijective labeling by integers respecting addition in both directions.

No multiplication law for labels is required. A version using only a dense record with distances unchanged by time shifts, and injectivity of all shifts, also suffices. [Explorer.lean](Explorer.lean) and [Ticks.lean](Ticks.lean) give the precise quantifiers.

**Proof idea.** The additive label of the identity rule has every signed multiple. Applying those rules to each individual shift gives all its repetitions and an inverse. The zero repetition is an idempotent shift and therefore fixes every point. This supplies a distance-stationary record along the orbit.

Extend addition and subtraction of indices to the metric completion. This gives a continuous translation structure on the entire space by [Extend](Extend.lean) and [Transport](Transport.lean). If a uniform move has two different displacement vectors $p,q$, use a continuous path to interpolate between the two corresponding inputs in reverse order. Composing this interpolation with the displacement function gives a sphere-valued function taking $p,q$ to $q,p$. Adding it pointwise to the input defines a shift sending both points to $p+q$, contradicting injectivity. [Collision.lean](Collision.lean) checks this argument.

So the shifts are exactly translations. They reach every point and are closed under composition. The [earlier classification](Base.md) gives the circle or the line. A single translation cannot have dense signed multiples on the real line. Conversely an irrational rotation supplies the record on a circle.

## Arbitrarily fine round trips

Suppose the space is complete. Fix two distinct landmarks $a,b$ a distance $D$ apart. For every $\epsilon>0$ and every finite list of requested points require a cyclic list starting at $a$ with $2m$ edges, $m>0$. Require

* edge lengths at most $\delta\le\epsilon$ and $m\delta\le D+\epsilon$,
* a visit within $\epsilon$ of $b$ and every requested point,
* equal distances between positions $i$ and $i+m$ for all $i$.

There is no prior group, coherent time scale across experiments, or shortest path assumption. This test is equivalent to a circle up to scale, and the circumference is $2D$ for those landmarks. It is quantified over all finite requests and all precisions.

A visit near $b$ forces the half-lap separation to be at least $D-3\epsilon$. The triangle inequality on the two parts of a half-lap then controls every distance between marks to within $4\epsilon$ of the equally spaced circular value. The requested points fit to $6\epsilon$. Compactness of the product of circles indexed by all points gives a single exact distance representation. If its image missed an open arc, cut there and use real coordinates. Opposite marks exchange order over a half-lap. Small steps force them close together at some point, contradicting their separation. Completeness turns the dense image into the whole circle.

See [Lap](Lap.lean), [Fit](Fit.lean), [Assembly](Assembly.lean), [OpenGap](OpenGap.lean), [NoGap](NoGap.lean) and [Criterion](Criterion.lean). If the experiments are actual repetitions of individual shifts and additive integer labels are available, the equal half-lap condition follows automatically by [Cycles](Cycles.lean).

## A looser cost condition

The following extension is a **written argument**, outside the Lean audit. It explains how far cost can be relaxed when fuller timing data are available.

Keep completeness and at least two points. Suppose any finite list can be approached to within any tolerance by a cyclic list with steps below the tolerance. Assume that shifting all indices cyclically preserves every pairwise distance. Suppose a common constant $B$ bounds the cost of all chosen lists, with no relation imposed between $B$ and a diameter.

A finite $r$-separated set of at least two points has at most $2B/r$ members. Visit it within $r/4$, choose one occurrence per point, order them around the list and sum the intervening costs. This proves total boundedness and hence compactness. Request finer and finer finite nets with tolerance tending to zero. The resulting lists cover the whole space to vanishing error.

For a list of $N$ positions, put $P_N(t)=p_{\lfloor Nt\rfloor}$ with cyclic indexing and $t$ in turns. The common step size $s$ satisfies $Ns\le B$. Thus

$$
 d(P_N(t),P_N(u))\le B\,d_{\mathbb T}(t,u)+2s.
$$

Here the subscript labels a list, with no need for uniqueness at a given size. Extract a subsequence converging on rational positions by compactness. The displayed estimate gives uniform convergence by using finite rational nets. The limit $P$ is Lipschitz and onto. Simultaneous shifts preserve distances in the limit because the floor operation changes each shifted index by at most one extra tick.

The periods $K=\{t:P(t)=P(0)\}$ form a proper closed subgroup of the circle. It is finite because arbitrarily small positive periods would give arbitrarily fine nets of periods. If it has order $k$, the map $Q(t)=P(t/k)$ is a well-defined homeomorphism of the circle onto the space. The original distance in these coordinates has the form $h(t-u)$, with $h$ symmetric, subadditive, periodic and at most $(B/k)d_{\mathbb T}(t,u)$ at displacement $t-u$.

Let $L=\sup_{0<t\le 1/2} h(t)/t$. Then $0<L<\infty$ and $h(t)/t\to L$ as $t\downarrow0$. Indeed, write any fixed $a\in(0,1/2]$ as $mt+v$, $0\le v<t$. The bound $h(a)\le m h(t)+Lv$ gives the required lower limit upon taking the supremum over $a$. Since $Q^{-1}$ is uniformly continuous, every sufficiently fine chain has cost at least $(L-\epsilon)$ times the angular distance between its endpoints. Subdivision of a short arc attains the matching upper bound $L$ times angular distance. Thus the intrinsic fine-chain length recovers an ordinary circle. Direct measurements need not already be arc distances. Conversely, fine equally spaced grids on any such translation-invariant Lipschitz circle provide the bounded-cost stationary lists.
