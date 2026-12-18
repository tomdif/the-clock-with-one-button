# Recognizing the clock from distances

Let $X$ be a connected metric space with at least two points. A point $b$ is opposite $a$ when

$$
 d(x,a)+d(x,b)=d(a,b)\quad\text{for every }x.
$$

This says each stop individually fits a trip from $a$ to $b$ without adding distance. It is stronger than $b$ being farthest from $a$. A pair $x,y$ is incompatible from $a$ when $d(x,y)>|d(x,a)-d(y,a)|$. In either order one has to pay extra to visit both before arriving at the farther one. These definitions use only distances.

## The smallest possible number of incompatible stops

Suppose every point has an opposite. Then the following hold.

1. Every starting point has two incompatible stops.
2. If one starting point has no triple of pairwise incompatible stops, the space is isometric to a shorter-arc circle after one change of units.
3. The circle has both properties at all starting points.

[Minimum.lean](Minimum.lean), [CircleStops.lean](CircleStops.lean) and [Synthesis.lean](Synthesis.lean) verify this claim. Equivalently, for every start there is a destination such that of any three proposed stops some two can be visited in some order on a route of exactly the original distance. Repetitions are allowed. Proposing one stop three times forces the opposite property directly. This is a test on at most five locations applied universally.

**Proof.** Opposite points $a,b$ are at a common diameter $D>0$. For any $x,y$, the estimates on $d(x,y)$ via $a$ and via $b$ add to $2D$. Every opposite pair has this diameter. Write $r_x=d(x,a)$. Connectedness gives a point $z$ at $D/2$ from $a$. Its opposite $w$ also has radius $D/2$, and $d(z,w)=D$, giving the promised incompatible pair.

Assume no incompatible triple from $a$. Group each $x$ according to whether $d(x,z)\le D/2$ or $>D/2$. In the first class each point is at least $D/2$ from $w$. Away from the poles it is incompatible with $w$ since $|r_x-r_w|<D/2$. Thus two points of this class must be compatible with one another. The other class works with $z$ in place of $w$. Distances in either class are $|r_x-r_y|$, including the poles. For two points in opposite classes, replace the second-class point by its opposite. That puts it in the first class and changes its radius to $D-r_y$. The original distance must be

$$
 D-|r_x+r_y-D|=\min(r_x+r_y,2D-r_x-r_y).
$$

These are exactly the distance formulas at signed coordinates $\pm r_x/(2D)$ in a circle of circumference $2D$. The two classes fix a sign convention.

Why does the image cover the whole circle? It is connected and contains the opposite of each of its points. Given a desired position $q$, look at distances to the position a quarter-turn beyond it. Opposite image points give readings on either side of $D/2$, inclusive. Connectedness supplies equality. Exactly $q$ and its opposite have that reading, so both are present. This proof needs no prior completeness or geodesic structure. Conversely, three marked points on the circle always put two in the same closed semicircle from the start toward its opposite. Visit that pair in radial order.

## Checks on the hypotheses

* The interval has no incompatible triple from its left endpoint. Interior starts lack opposites.
* The two-dimensional torus with the sum of its two arc distances is connected and has opposites. From zero, small steps east, north and west are mutually incompatible. Translation gives the same obstruction everywhere.
* A regular even polygon with the arc distances inherited from its circumscribed circle has opposites and no incompatible triple. It is disconnected. The metric on the vertices alone omits the arcs.

The first hypothesis is a classical notion, as in [Dress, Huber and Moulton on antipodal metrics](https://research-portal.uea.ac.uk/en/publications/antipodal-metrics-and-split-systems/). There are other finite tests for circular metrics. [Dress, Maehara, Pang and Zeng](https://doi.org/10.1007/978-3-030-27195-4_8) studied four-point tests for isometric embedding into a metric circle. Our package checks a condition at a single origin given the global opposite property, recovers the entire connected space and gives quantitative versions. These distinctions alone do not demonstrate priority.

## Measurements with error

For $D>0$ and $0\le 2\epsilon\le D$, `Stops` means that distances are bounded above by $D$. Each start $a$ has a destination $b$ at distance at least $D-\epsilon$. For every choice of three candidate stops there is an ordering of two that yields a three-edge trip from $a$ to $b$ of cost at most $D+\epsilon$. Here $\epsilon$ is slack in a route test, not the uncertainty of each raw instrument reading.

* On a connected space choose any origin and a point at distance $D/2$. Use the signed formula of the proof. Pairwise distances in the fit have errors at most $12\epsilon$. Every point of the circle is within $20\epsilon$ of its image. See [Stops](Stops.lean), [Radii](Radii.lean), [Quarter](Quarter.lean), [Coverage](Coverage.lean) and [ExactFit](ExactFit.lean).
* On a finite sample or any other space, include one chain of steps of length at most $\epsilon$ joining points separated by at least $D-\epsilon$. Let $B$ be twice the initial distance to the first chain reading at or beyond $D/2$. Then $D\le B\le D+2\epsilon$. The circle of circumference $2B$ fits the readings to within $36\epsilon$ and the image covers to within $60\epsilon$. Matching every point within that coverage radius gives a relation covering both sets whose pairwise distances differ by at most $156\epsilon$. These constants are upper bounds. See [Trail](Trail.lean) and [Certificate](Certificate.lean).
* Conversely, suppose there is a relation covering both a space and a circle of circumference $2D$, with pairwise distance differences at most $\delta>0$. The sample test passes with diameter bound $D+\delta$ and slack $2\delta$. Transfer three-edge trips and use a sufficiently fine half-circle grid. See [Sample.lean](Sample.lean).

A finite test describes the measured metric. It gives no guarantee against unseen extra points.

## From geometry to the operations

A **shift** is a continuous map $u:X\to X$ with $d(u(x),x)$ independent of $x$. In circle coordinates the continuous displacement $u(x)-x$ takes at most two values, hence is constant. Shifts are precisely rotations, with composition corresponding to addition of angles. Doubling a shift now means applying it twice. The [one-button theorem](Proof.md) recognizes the integers using only this one operation and continuity.

There is also a way to discard the topology on the set of shifts. Keep their composition table. Consider *every* function $F$ on shifts, asking only that $F(g(u))=g(F(u))$ for every composition-preserving $g$, including discontinuous and noninvertible ones. The answers are exactly the same integer operations.

Here is why. In the abstract circle group take an element $x$ of infinite order. Commuting with the zero endomorphism forces $F(0)=0$. Every endomorphism killing $x$ therefore kills $F(x)$. The common kernel is $\mathbb Z x$. In the quotient by $\mathbb Z x$, characters into $\mathbb Q/\mathbb Z\subset\mathbb T$ separate every nonzero element. Thus $F(x)=nx$. Every assignment $x\mapsto y$ extends to an abstract endomorphism because the circle group is divisible, hence injective. Commuting with that extension gives $F(y)=ny$ for every $y$. The converse follows from additivity of $g$. See [Center](Center.lean), [Natural](Natural.lean) and [Addition](Addition.lean).

The two characterizations exchange assumptions. One uses continuity and only the doubling operation. The other uses every algebraic endomorphism and requires no regularity of the candidate. The recovered ring has a unique integer labeling preserving both operations. Kernel size detects absolute value of nonzero integers, kernel inclusion gives divisibility, and sums of four squares identify nonnegative differences. See [Return](Return.lean) and [Synthesis](Synthesis.lean).
