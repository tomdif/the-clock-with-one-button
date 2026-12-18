# How much of the circle can arithmetic see?

## Different rulers on the same space

Take ordinary arc distance $d$ in turns. For every real $c\ge0$ define

$$
 d_c(x,y)=\frac{d(x,y)}{1+c\,d(x,y)}.
$$

The transformation preserves the topology and equality of distances. Therefore it preserves the entire set of continuous constant-displacement moves, their composition table, the continuous rules, and all the recovered operations and integer readings. Nevertheless these metrics are pairwise different even up to similarity. Their equilateral side divided by diameter is $(2+c)/(3+c)$, strictly increasing in $c$. See [Gauge](Gauge.lean), [Warp](Warp.lean) and [Separation](Separation.lean).

Measure journeys instead. Every chain with $d_c$ step size at most $\delta$ has total cost at least $(1-c\delta)d(x,y)$. Subdivide a shortest original arc to get a chain with cost at most $d(x,y)$ at every requested resolution. The limiting least cost is exactly the unwarped arc distance. [Lengths.lean](Lengths.lean) proves existence and uniqueness of that reading.

This example preserves equal lengths and changes direct journeys. The [recalibration example](Proof.md#how-a-tiny-change-can-move-an-answer-half-a-turn) preserves direct journeys and changes equal lengths. The distinction matters when claiming something is recoverable from data.

## A different topology with the same integer operations

This counterexample is a **written proof**. The accompanying Lean audit covers the preceding family of rulers. For background on one-dimensional solenoids, see [Miles, Staines and Ward](https://arxiv.org/pdf/1306.6030#page=9).

List the primes once each as $p_1,p_2,\ldots$, and write $P_0=1,\ P_j=p_1\cdots p_j$. Take the inverse limit

$$
 G=\{(x_j)_{j\ge0}\in\mathbb T^{\mathbb N}:p_j x_j=x_{j-1}\ \text{for } j\ge1\},
 \qquad d(x,y)=\max_{j\ge0} 2^{-j}d_{\mathbb T}(x_j,y_j).
$$

The group is compact and metrizable. The image of $\iota(t)=(t/P_j\bmod1)_j$ is dense since each finite initial segment is determined by its last coordinate. Thus $G$ is connected. The integer multiples of $\iota(\sqrt2)$ are dense by irrational rotation at every finite stage.

Every positive-radius sphere around zero has only singleton connected subsets. Indeed, one of finitely many coordinates must achieve its radius. At each such coordinate there are at most two possible values attaining the maximum. The zeroth coordinate is therefore in a finite set. Once that coordinate is fixed, the $j$-th coordinate has at most $P_j$ choices. A connected subset must be constant in every coordinate. Since the image of $x\mapsto u(x)-x$ is connected for any continuous shift $u$, all shifts are translations. Evaluation at zero and the translation map are continuous inverses for the pointwise topology.

Every continuous character $G\to\mathbb T$ factors through a coordinate. Its kernel contains the kernel of projection to a sufficiently late coordinate. Indeed, that subgroup lies in any prescribed neighborhood of zero for sufficiently late stages, and a subgroup of the circle inside the open quarter-turn arc about zero is trivial. Projection is a quotient map by compactness. The resulting continuous character of the circle is an integer multiplication. On $\iota(t)$ each character therefore has slope $k/P_j$ for some integer $k$.

For a continuous endomorphism $F$ of $G$, let $r$ be the slope of its zeroth coordinate on $\iota(t)$. Its coordinate $j$ must have slope $r/P_j$ by compatibility. If the reduced denominator of $r$ contained a prime $p$, taking $j$ large enough would put $p^2$ in the reduced denominator of $r/P_j$. This is impossible because every $P_k$ is squarefree. Thus $r$ is integral. Density gives $F(x)=rx$ on all of $G$.

For $m\ne0$, choose a stage after all prime divisors of $m$ have occurred. Later bonding maps permute the $m$-torsion of the circle. Projection to that stage identifies $G[m]$ with the cyclic group of order $|m|$. Consequently erasure sizes and divisibility agree with the circle's, and the integer ring gives the same order test. Even the exact Lipschitz constant of multiplication by $m$ is $|m|$, by the coordinate inequalities and evaluation at $\iota(t)$ for small nonzero $t$.

Yet $G$ is not path connected. A path starting at zero lifts in each coordinate to a continuous real path starting at zero. The bonding equations hold exactly for the lifts, since any integer discrepancy is continuous and zero at the start. Such a path stays in $\iota(\mathbb R)$. In the fiber over zero, this image has only countably many points, from integer $t$. The fiber itself has uncountably many points by the successive choices of roots. So $G$ cannot be homeomorphic to the circle.

One way to see the difference experimentally uses small repeated moves. Fix $j$ and take a translation step with distance $s<1/(2^{j+1}P_j)$. Short real representatives $v_0,v_j$ of its zeroth and $j$-th coordinates satisfy $|v_0|\le s,\ |v_j|\le2^j s$. Both $P_jv_j$ and $v_0$ lie strictly between $-1/2$ and $1/2$, so their congruence gives equality. If a walk from zero reaches within $1/4$ of $\iota(1/2)$ and closes after $N$ such steps, $v_0\ne0$ and $Nv_j$ is a nonzero integer. The cost $Ns\ge N|v_0|\ge P_j$ has no uniform upper bound as the resolution improves. Ordinary circles admit a constant budget.

Thus even having the same integer operations, kernel counts, compactness, connectedness and a dense trajectory does not force the circle. The hypotheses selecting the geometry do real work.
