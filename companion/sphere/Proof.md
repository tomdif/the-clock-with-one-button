# When the globe can fool a clock test

[Clock companion](../README.md) · [Circle theorem](../../proofs/Proof.md) · [Try fitting the marks](https://tomdif.github.io/the-clock-with-one-button/companion.html#sphere)

This note studies a single direction on a round three-sphere. The rigid fit in section 2 is formalized in [SphereClockMinimax.lean](../SphereClockMinimax.lean#L206). The reduction in section 3 and the regularity argument in section 4 are written proofs. The numerical enclosures have a separate rational certificate.

## The shortest explanation

An ordinary clock hand has just one circular track. On the three-sphere, a direction can also choose **which circle through the pole it follows**. Doubling keeps that circle. A deformation that changes tracks almost identically before and after doubling is hard for this particular test to see.

Two marked points expose it. In the example below, points initially **93.32336° apart** end up **86.67664° apart**. Every rigid motion preserves their original distance. At least one of the two marks must therefore miss by half the difference, **3.32336°**. The identity motion actually attains this best possible worst error. Meanwhile the largest disagreement between the two orders of doubling is about **0.25250530°**.

All these numbers refer to the round three-sphere in four real coordinates. The mechanism can be drawn in a two-dimensional section. It does not affect the film’s one-degree result for ordinary circular clocks.

## 1. The family, with the size of the stretch and its transition width separated

Use angular distances in radians unless marked with a degree sign. Write a point of the unit three-sphere as $q=(a,r u)$, with $a^2+r^2=1$, $r\ge0$, and $u\in S^2$ away from the poles. Set $e=(1,0,0,0)$ and

$$
 D(a,v)=(2a^2-1,2av),\qquad
 b_c(u)=\frac{(cu_1,u_2,u_3)}{\|(cu_1,u_2,u_3)\|}.
$$

For $0<\lambda,s\le1$, put

$$
 A(x)=1+\frac{\lambda x}{x+s^2},\qquad
 U(a,ru)=(a,r b_{A(r^2)}(u)).
$$

Fix both poles. The original example has $\lambda=s=1/8$.

This is a real analytic diffeomorphism. For $v=ru$ the denominator of the transformed spatial vector is the square root of

$$
 1+\frac{A(|v|^2)^2-1}{|v|^2}v_1^2 .
$$

The quotient has a removable singularity at zero. The inverse keeps $a,r$ and uses $1/A(r^2)$. The differential at the north pole is the identity. Varying the amplitude from zero proves degree one.

Measure two errors

$$
 \delta(U)=\max_q d(U(Dq),D(Uq)),\qquad
 R(U)=\inf_{T\text{ a round isometry}}\ \max_q d(Uq,Tq).
$$

The second comparison allows even isometries moving the pole. The answer will also hold if the comparison is restricted to pole-fixing isometries.

## 2. The exact best rigid fit

For two positive scale factors $c,d$ and $z=\sqrt{u_2^2+u_3^2}/|u_1|$, the angle between $b_c(u)$ and $b_d(u)$ is

$$
 |\arctan(z/c)-\arctan(z/d)|.
$$

The cases on the axes follow by continuity. Its maximum is attained at $z=\sqrt{cd}$, because its tangent is $|c-d|z/(cd+z^2)$. At that maximum,

$$
 \sin\alpha=\frac{|c-d|}{c+d},\qquad
 \cos\alpha=\frac{2\sqrt{cd}}{c+d}.
$$

When the spatial radius is $r$, the angle $\theta$ on the full sphere satisfies $\sin(\theta/2)=r\sin(\alpha/2)$, by comparing chord lengths.

Set $C=A(1)$. The error from the identity is largest on the equator, since both the radius and the maximal direction change increase with $r$. This gives the upper bound $\arcsin((C-1)/(C+1))$. For a matching lower bound, choose any unit vector $w$ perpendicular to the first spatial axis $i$. Use the equatorial pair

$$
 q_\pm=\left(0,\frac{i\pm\sqrt C\,w}{\sqrt{1+C}}\right).
$$

Before deformation their separation is $2\arctan\sqrt C$. Afterwards it is $2\arctan(1/\sqrt C)$. Every isometry preserves separation, so by the triangle inequality its maximum error on this pair is at least half the decrease. This matches the identity bound. Therefore

$$
 \boxed{R(U)=\arcsin\!\frac{\lambda}{2(1+s^2)+\lambda}.}
$$

The identity is the unique minimizer. For equality, the two deformed points must lie in order along the shortest arc between $Tq_+$ and $Tq_-$, with each endpoint exactly $R$ farther out. The arc has length strictly less than $\pi$, and extending the known inner arc gives the original two endpoints. Thus $T$ fixes these pairs for every $w$. They span the equatorial subspace. An isometry of the round sphere is orthogonal, as preservation of angles preserves dot products against an orthonormal basis. The only other possible action would exchange the two poles and incur error $\pi$.

At $\lambda=s=1/8$ the exact value is **$\arcsin(4/69)$**. The orthogonal witness in the original note gives the slightly smaller lower bound $\arctan(4/69)$.

## 3. The exact reduction of the doubling test to one variable

Let $x=r^2,\ y=4x(1-x),\ c=A(x),\ d=A(y)$. The doubled spatial radius is $\sqrt y$. Both outputs have the same scalar coordinate and spatial radius. Their spatial directions differ by the two stretches above, up to a common sign when $a<0$. At either vanishing radius the disagreement is zero.

Maximize over $u$ first. The chord identity gives

$$
 \boxed{\sin^2\!\frac{\delta(U)}2=\max_{0\le x\le1}
 F(x),\quad F(x)=\frac y2\left(1-\frac{2\sqrt{cd}}{c+d}\right).}
$$

Equivalently $F=y(c-d)^2/[2(c+d)(\sqrt c+\sqrt d)^2]$, useful for numerical evaluation. Just one remaining real parameter is sufficient for the *global* maximum.

For the original parameters put

$$
 p=(1+72x)(1+64y),\qquad q=(1+72y)(1+64x).
$$

Then $c/d=p/q$. For a positive threshold $k$, $F<k$ follows at once if $y\le2k$. When $y>2k$, squaring two positive quantities shows that $F<k$ is equivalent to

$$
 P_k(x)=4k(y-k)(p+q)^2-y^2(p-q)^2>0.
$$


[certify.py](certify.py) uses rational arithmetic without special libraries. For the upper endpoint of the claimed angle interval it rounds $k=\sin^2(\delta_{\rm upper}/2)$ down. It then proves $P_k>0$ on $[2\cdot10^{-6},1-2\cdot10^{-6}]$ by subdivision into 27 pieces. On each piece the degree-ten polynomial has strictly positive Bernstein coefficients. The Bernstein basis functions are nonnegative and sum to one. The two end strips satisfy $y/2\le4\cdot10^{-6}<k$. For the lower endpoint it rounds $k$ up and checks $P_k<0,\ y>2k$ at $x=0.023518255$. The witness direction uses $z=\sqrt{cd}$. The angle conversions use alternating series bounds for Machin’s formula and sine.

| Quantity | Strict lower bound | Strict upper bound |
|---|---:|---:|
| Worst doubling disagreement | 0.252505299942° | 0.252505299943° |
| Best rigid uniform error | 3.323357673986° | 3.323357673987° |
| Ratio of the two errors | 13.16153 | 13.16154 |

Run `python3 certify.py` to reproduce [the certificate](certificate.json). It checks these numerical enclosures given the geometric reduction. The geometric proof is written mathematics.

## 4. What uniform regularity buys

For a stretch $b_c$, its speed as $c$ varies is $z/(c^2+z^2)\le1/(2c)$. Therefore, with $r'=2|a|r$ and $m=\min(r,r')$,

$$
 \begin{aligned}
 \delta_q &\le \tfrac12 r' |A(r^2)-A((r')^2)|\\
 &\le \frac{m\lambda s^2}{m^2+s^2}\le \tfrac12\lambda s .
 \end{aligned}
$$

Here $r'\le2m$ and the first step bounds distance by length of the path varying the stretch. Likewise

$$
 d(Uq,q)\le \frac{\lambda r^3}{2(r^2+s^2)}.
$$


**Smoothness alone does not even force convergence.** Fix $\lambda=1$ and let $s$ decrease to zero. Then $\delta(U)\le s/2\to0$, while $R(U)\to\arcsin(1/3)\approx19.47122^\circ$. Each map fixes the poles and has identity derivative there. Even the Lipschitz constants of the maps and their inverses are uniformly at most $9/4$. Indeed the round metric in polar angle $t$ has length element squared $dt^2+\sin^2t\,|du|^2$. At fixed $t$, the normalized linear map and its inverse have derivative norm at most $2$ by the ratio of largest to smallest singular value. The additional radial-to-angular term has norm at most $r|\partial_t A(r^2)|/(2A(r^2))\le1/4$, since $r|\partial_r A(r^2)|\le\lambda/2$. The inverse has the same speed estimate by the chain rule. Add these operator bounds and integrate along shortest arcs.

**Uniform control of the first-order approximation does give a rate.** Suppose $V:S^3\to S^3$ is continuous, of degree $\pm1$, fixes $e$, and for a linear map $B$ satisfies

$$
 d(V(\exp_e(tu)),\exp_e(tBu))\le L t^{1+\gamma}
 \qquad(0\le t\le t_0,\ |u|=1),
$$

where $0<\gamma\le1$. Here $\exp_e(v)=(\cos |v|,\sin |v|\,v/|v|)$ with its continuous value at zero. For a uniform conclusion the constants $L,t_0,\gamma$ must be shared across the clocks.

Take a power of two $M\ge\pi/t_0$. Doubling has Lipschitz constant at most two, by its radial derivative and the ratio $|\sin(2t)|/\sin t$. Start at angle $t/M$ and iterate. The initial error is multiplied by at most $M$, and the subsequent errors sum to at most $(M-1)\delta$. Thus for $0\le t\le\pi$,

$$
 d(V(\exp_e(tu)),\exp_e(tBu))\le
 \eta=(M-1)\delta+L\pi^{1+\gamma}/M^\gamma .
$$

For $B=I$, this already bounds the error from the identity. For general $B$, assume $\eta<\pi/2$.

* Comparing $u,-u$ at $t=\pi$ shows $\operatorname{dist}(|Bu|,\mathbb Z)\le\eta/\pi$. Connectedness of the unit direction sphere forces a single nearest integer $p$. If $p=0$, $V$ is within $2\eta<\pi$ of the constant map, impossible by degree.
* Otherwise the singular values lie within $\eta/\pi$ of $p$. The orthogonal polar factor $Q$ of $B$ satisfies $\|B-pQ\|\le\eta/\pi$. The exponential is 1-Lipschitz, so $V$ lies within $2\eta<\pi$ of $(\cos(pt),Qu\sin(pt))$.
* Normalized straight interpolation between non-antipodal outputs gives equal degrees. The model has degree $p\det Q$, obtained by integrating the signed volume factor $p\sin^2(pt)\det Q$ relative to $\sin^2t$ on $0\le t\le\pi$. Hence $p=1$. This gives a rigid comparison with error at most $2\eta$.

For fixed positive $L,t_0$, choose the next power of two above $(L\pi^{1+\gamma}/\delta)^{1/(1+\gamma)}$ for small $\delta>0$. This gives order $\delta^{\gamma/(1+\gamma)}$.

**The exponent is optimal under this hypothesis.** Set $\lambda=s^\gamma$. The identity error above is at most $r^{1+\gamma}/2$, since $v^{2-\gamma}\le 1+v^2$ for $v=r/s$. Thus the same local estimate holds with $B=I,L=1/2$ for every $s$. Yet

$$
 R(U)\ge s^\gamma/5,\qquad \delta(U)\le s^{1+\gamma}/2 .
$$

No larger exponent works uniformly. In particular a common quadratic remainder gives exactly the square-root rate in the worst case. This result concerns one-input spherical calibrations. It makes no claim about combining two spherical inputs or about priority.
