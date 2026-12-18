# Why the hypotheses are enough

A **shift** is any continuous self-map $u$ with $d(u(x),x)$ independent of $x$. Work in a nontrivial metric space $X$. Assume shortest paths parametrized by length, transitivity by shifts and closure of all shifts under composition.

The hard step is to obtain a one-dimensional neighborhood. A transitive group of isometries alone would allow arbitrarily many directions. No local compactness or dimension is assumed here.

## 1. What an observer can measure

If a shift fixes one point, its displacement is zero everywhere. Given a shift $u$, choose a shift $v$ taking $u(x)$ back to $x$. Then $vu$ fixes $x$, and $uv$ fixes $u(x)$. Both are shifts by closure, so both are identities.

Now $d(u(x),v(x))$ is the displacement of $uv^{-1}$ at $v(x)$. Hence it is independent of $x$. In particular a shift is specified by what it does at one point. Denote the unique shift sending $y$ to $x$ by $T(y,x)$.

Fix an origin $a$ for the proof. At any point $z$, the function $x\mapsto T(a,x)z$ is a surjective isometry taking $a$ to $z$. Distance preservation follows from the preceding observation and surjectivity follows by applying reachability at $z$. This supplies transitive isometries without assuming the shifts themselves are isometries.

Two continuous maps will be used. The first is $(x,z)\mapsto T(a,x)z$, isometric in $x$ and continuous in $z$, hence jointly continuous by the triangle inequality. The second is $Q(x,y)=T(y,x)a$. It satisfies

$$
 d(Q(x,y),a)=d(x,y),\qquad
 d(Q(x',y'),Q(x,y))=d(x',T(y,x)y').
$$

The second equality evaluates both shifts at $y'$. It proves continuity without a differentiability or uniform regularity assumption. See [Compose.lean](Compose.lean).

## 2. A sphere cannot carry a path with distinct endpoints

If $g:X\to X$ is continuous and takes values at a fixed distance from $a$, then $U(z)=T(a,g(z))z$ is a shift. At each $z$ the two shifts $U$ and $T(a,g(z))$ agree there. They agree everywhere. Evaluating at $a$ gives $g(z)=U(a)$.

If a continuous sphere path $f$ has different endpoints, precompose it with $z\mapsto d(z,f(0))/d(f(0),f(1))$, clipping the parameter to the unit interval if needed. This gives a forbidden nonconstant $g$. This argument excludes nonconstant paths. It makes no assertion of total disconnectedness.

## 3. A path across a square at constant height

Here is the auxiliary analytic result from [Level.lean](Level.lean). Let $G\ge0$ on the unit square be 1-Lipschitz in the sum metric. Suppose $G(0,u)<b$ and $G(1,u)\ge b+\eta$ for all $u$, with $\eta>0$. There is a continuous path from bottom to top on which $G$ is constant, with level within $2\eta$ of $b$.

* Take an integer $k>6/\eta$, then let $m$ grow and use $n=km$ subdivisions on both axes. Put $\delta=2/n$. Every cell has diameter at most $\delta$. At centers $b+3i\delta$ for $0\le i<m$, bands of radius $\delta$ are disjoint. One contains at most $4kn$ vertices, since $(n+1)^2\le4n^2$. [Select.lean](Select.lean)
* Color vertices by which side of that center they occupy. A cell with both colors has all corners in the band. Mark the band vertices reachable from the bottom by steps of length at most $\delta$ in the band. Markers agree throughout each mixed cell. On an oriented edge use the color difference, coded by $0,1$, multiplied by the starting marker. Each cell has zero circulation. For mixed cells one common marker factors out. For the other cells all differences are zero. Summing the balances, the vertical boundaries have zero contribution and the bottom telescopes to one. The top cannot be unmarked. [Flux.lean](Flux.lean)
* A crossing can be shortened to at most the number of available vertices. Read the chain at equally spaced times. For times $s,t$ the distance is at most $8k|s-t|+\delta$, and the two heights differ by at most $2\delta$. This is where the choice of a sparse band matters. A bare connected level set need not give a path. [Chains.lean](Chains.lean)
* Use compactness of the square and the finite intersection property in its product over all times. Closed endpoint conditions, the distance bound and the height bound survive with zero error. One obtains a Lipschitz path of constant height. Lean uses the graph $(s,u,2+G(s,u))$ with the maximum metric, so height plus two is exactly distance to the origin. The only compact patch used here is the graph itself. [CompactPath.lean](CompactPath.lean) and [Sweep.lean](Sweep.lean)

## 4. Every short path fills a neighborhood

Take a unit-speed geodesic $f$ from $a$ to $b$, $0<D=d(a,b)\le1$, with midpoint $x=f(D/2)$. For $z$ satisfying $d=d(a,z)<D/4$, let $g$ be a shortest path from $a$ to $z$. Put

$$
 G(s,u)=d(f(Ds),g(du)).
$$

It satisfies the Lipschitz bound above. Its left values are at most $d$, and its right values are at least $D-d$. Use $b_{\rm level}=D/2$ and arbitrarily small $\eta>0$.

On the resulting level path the comparison $Q(f(Ds),g(du))$ lies on one sphere about $a$. Its endpoints must coincide by step 2. Write the horizontal endpoint coordinates as $s_0,s_1$. The bottom comparison is $f(Ds_0)$. At the top this implies

$$
 f(Ds_1)=T(a,f(Ds_0))z.
$$

The right side has distance $|Ds_0-D/2|\le2\eta$ from $T(a,x)z$ by step 1. The track of $f$ is compact and thus closed. Letting $\eta$ decrease proves $T(a,x)z$ lies on that track. The image of the open ball $B(a,D/4)$ under the invertible shift $T(a,x)$ is an open neighborhood of $x$. [Interior.lean](Interior.lean)

Transitive isometries now imply there is a fixed $\varepsilon>0$ such that every sphere of radius below $\varepsilon$, at every center, has at most two points. In that neighborhood one can only advance or retreat along the same segment. [Branches.lean](Branches.lean)

## 5. The two global shapes

Small two-point spheres make the interior of each shortest segment open. A shortest trip from outside the segment to an interior point must pass an endpoint. For a point $z$ outside the track this gives

$$
 d(z,f(t))=\min(d(z,a)+t,\ d(z,b)+D-t).
$$

[Routes.lean](Routes.lean) proves this assertion and the distance formula for points on the opposite side of a segment.

**Unbounded distances.** Place the midpoint of a segment of length greater than $2R$ at a chosen origin using an isometry. Every point within distance $R$ lies on that segment by the endpoint formula. Fix distinct landmarks $a,b$. On every bounded region containing both, the coordinate

$$
 q(x)=\frac{d(x,a)^2-d(x,b)^2}{2d(a,b)}
$$

is an interval coordinate up to translation and sign, as direct expansion shows. The same formula works on overlapping regions. The image contains points at every distance on both sides of $q(a)$ by using longer segments. It is the full line. [Line.lean](Line.lean)

**Bounded distances.** A sufficiently small closed ball about $a$ is compact by step 4. Compactness propagates to larger balls. In fact, if the closed balls of radii $r,s$ about $a$ are compact, the ball of radius $r+s$ is contained in the continuous image of their product by $(x,z)\mapsto T(a,x)z$. For a target $y$, take $z$ on a shortest trip to $y$ at distance $\min(s,d(a,y))$ from $a$, and take $x=T(z,y)a$. Then $d(x,a)=d(z,y)\le r$. This proves the claimed containment and compactness. Iteration gives a compact space, hence an attained diameter $D$.

Use $2D$ as length unit. The earlier [chart construction](Classification.lean) sends one diameter segment to a half-circle, according to distance from its initial point. The remaining points go to the opposite half by the same distance with reversed sign. The endpoint and opposite-side formulas give an isometry onto the circle. The new [scale](Scale.lean) and [change of units](Units.lean) proofs transport moves, rules and observations without a choice of units in the theorem.

## 6. Arithmetic in both directions

In circle coordinates the difference $u(x)-x$ is continuous and takes at most two values, since its norm is constant. It is constant by connectedness. This identifies shifts with rotations, homeomorphically for pointwise convergence. A rule is now a continuous group endomorphism of the circle. The classification by an integer winding number is proved in [CircleIntegerGeometry.lean](CircleIntegerGeometry.lean). Addition of the outputs and composition of rules give ordinary addition and multiplication of those numbers. Two bijective readings would differ by an automorphism of the integer ring. Such an automorphism fixes one and hence every integer. See [Integers.lean](Integers.lean).

The kernel of the $n$-fold rotation rule for $n\ne0$ consists of the $|n|$ rotations by multiples of $1/|n|$ turns. Inclusion of kernels gives divisibility with the stated direction, including the zero rule. Nonnegative differences are sums of four integer squares, so weak order can be read from the two operations. [Observations.lean](Observations.lean)

On the line, continuity and constant displacement force the signed translation distance to be constant. Halving this signed distance gives a continuous composition-preserving rule whose sum with itself is the identity rule. A bijective reading as integers must send the identity rule to one, by multiplication. No integer can double to one. [Half.lean](Half.lean) and [Return.lean](Return.lean) establish the converse and uniqueness up to scale.

## 7. The strict triangle and noisy readings

Place a triangle vertex at zero on the normalized circle. Let the distances to the other vertices be $r,s$. On the same side, those vertices are $|r-s|$ apart. On opposite sides the distance is $\min(r+s,1-r-s)$. Only the last choice $1-r-s$ can give a strict triangle. Thus each strict perimeter is exactly one in normalized units. The circle has such triangles, for example thirds of a turn. The line has none. See [Triangle.lean](Triangle.lean), [Evidence.lean](Evidence.lean) and [Test.lean](Test.lean).

With errors at most $\varepsilon$ per side, each triangle slack and the perimeter can change by at most $3\varepsilon$. Sharpness has two separate examples.

* On the line $-1,0,1$ the sides are $1,1,2$. Read them as $5/4,5/4,7/4$ with $\varepsilon=1/4$. The smallest reported slack is $3/4$, exactly $3\varepsilon$.
* On a circle of circumference one, report all three thirds as $17/48$ with $\varepsilon=1/48$. This passes the strict test, but the circumference estimate is too large by exactly $3\varepsilon$.

These are bounds for errors in the three observations. The geometric principles themselves remain exact.

## 8. Why each condition matters

The following independence examples are written arguments. The finite tests separately check the shear numerically with exact rational arithmetic.

| Condition removed | Example satisfying the others, including a strict triangle when required |
|---|---|
| Shortest paths | Replace circle distance $d$ by $\sqrt d$. The same maps are continuous and uniform, and three equally spaced points give a strict triangle. No distinct pair admits a midpoint. Such a midpoint would have old distances one quarter of the old separation to each endpoint. |
| Reachability | Take three unit intervals glued at one endpoint with path distance. The tips give a strict triangle. Every continuous self-map has a fixed point. If it moves the center into a branch, restrict to that branch, collapse the others to the center and apply the intermediate value theorem. The fixed point lies away from the center, so it is fixed by the original map. Thus only the identity is uniform and composition holds. |
| Composition | Use two circles with their maximum distance. Translations reach every point. Moving both coordinates at constant speeds along shortest arcs gives a shortest path, and one factor supplies a strict triangle. The shear below violates composition. |
| A strict triangle or an equivalent selector | The real line satisfies all three motion principles. All its uniform moves are translations and they admit a coherent halving rule. |

For the shear write $\ell(x)=d(x,0)$ on the unit circle. The moves

$$
 u(x,y)=(x+1/4,y+\ell(x)/4),\qquad v(x,y)=(x-1/4,y)
$$

both move every point by $1/4$, since $\ell(x)/4\le1/8$. Their composite $v\circ u$ moves different points by amounts ranging from $0$ to $1/8$. Both moves are homeomorphisms. This example explains why restricting the test in advance to familiar rigid translations would lose the force of the composition condition.

A related classical subject studies transitivity by **isometries** of constant displacement, as in [Berestovskii and Nikonorov, *Clifford-Wolf homogeneous Riemannian manifolds*](https://archive.ymsc.tsinghua.edu.cn/pacm_download/21/781-JDG-82-3-A1-berestovskii.pdf#page=1). The quantifier over continuous self-maps and the closure test here are substantive extra choices. The proof above does not invoke a manifold or a classification theorem for homogeneous manifolds. No claim of priority is made.
