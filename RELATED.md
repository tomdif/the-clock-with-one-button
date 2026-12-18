# What was already known?

[Project](README.md) · [Mathematical proof](proofs/Proof.md) · [Distance test](proofs/Geometry.md)

The film asks how the integers and their two operations can be reconstructed if the observer is given a continuous circle and its doubling map. Several classical results are close enough to explain why this works. This reading list is selective.

## The integers as maps of a circle

Start with a circle **already equipped with its group law**. Every continuous homomorphism of that group to itself is multiplication by some integer. Pointwise addition and composition of maps correspond to integer addition and multiplication. Salzmann, Grundhöfer, Hähl and Löwen state this ring identification explicitly in [*The Classical Fields*, Theorem 8.27, p. 95 (2007)](https://www.cambridge.org/core/books/abs/classical-fields/real-numbers/F142B333C646DE0926F276003A00166A). The [formalization](proofs/CircleIntegerGeometry.lean#L439) proves the identification in Lean.

## What a single operation determines

[Clark and Fokkink, *Topological rigidity of semigroups of affine maps* (2007), Theorem 2.5](https://sites.math.unt.edu/~alexc/CDSS_A_202699_O.pdf#page=3) gives a general criterion for continuous maps intertwining algebraic actions to be affine. For the doubling action on a finite product of circles with circle output, the relevant real-valued obstruction would have to satisfy $u(2x)=2u(x)$. Compactness bounds $u$, forcing it to vanish. Doubling forces the constant offset of the affine map to vanish too. In two variables the two neutral-input tests force the coefficients to be one.

Thus the exact one- and two-input results follow from classical machinery. The film starts from a single observed action and explicitly asks how a binary operation can be identified from it. Its compatibility and neutral-input conditions specify that operation uniquely. To formulate and prove this in Lean we use standard circle coordinates, where doubling can already be written as $x+x$.

## Uniform error

The [Bohr–van Kampen theorem discussed by E. A. Gorin (1970)](https://www.mathnet.ru/eng/sm3448) supplies the decomposition of a continuous circle-valued function on a compact connected group into a character and a continuous real correction modulo one. A character of a product of circles uses only finitely many coordinates. Continuity at zero puts the image of a subgroup varying freely in the remaining coordinates inside a small arc, so that image is trivial.

For a uniform doubling error $\eta<1/2$ turns, the correction can be normalized so that its real doubling discrepancy stays in $[-\eta,\eta]$. Connectedness prevents it from crossing to another integer. Its maximum absolute value $M$ satisfies $2M\le M+\eta$. This short deduction gives the bound. The project [proves it directly](proofs/Proof.md), including uniqueness, arbitrary products and sharpness. We have not established priority for the formulation.

## Recognizing the circle

The opposite condition is an antipodal metric condition. See [Dress, Huber and Moulton, *Antipodal metrics and split systems* (2002)](https://research-portal.uea.ac.uk/en/publications/antipodal-metrics-and-split-systems/). [Dress, Maehara, Pang and Zeng (2019)](https://doi.org/10.1007/978-3-030-27195-4_8) discuss four-point criteria for isometric embedding into a metric circle.

The [test in this repository](proofs/Geometry.md) assumes connectedness and a global opposite property. Its three-stop comparison is needed at only one start. The conclusion identifies the whole metric circle up to scale. The assumptions differ from four-point embedding tests, so the two criteria answer different questions. The [finite-sample theorem](proofs/Certificate.lean#L45) has its own stronger measurement requirements.

## Scope of the public claims

The contribution documented here is the connected exposition, precise hypotheses, quantitative results, examples, counterexamples and reproducible Lean proofs. We do not claim that each component is historically new. The words “derive” and “recover” mean that the specified operations have a unique arithmetic interpretation. They leave open why one should begin with those assumptions. They do not assert a unique foundation of arithmetic, a property of physical spacetime or a solution to an unrelated number-theory problem.
