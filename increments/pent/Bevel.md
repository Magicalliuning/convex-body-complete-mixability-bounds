# An interval of clipped squares at every copy count

Liuning Peng (Magicalliuning), with OpenAI Codex assistance in exploration, exact certificate construction and Lean formalization. December 2026.

## Statement

For every real p with **9/20 ≤ p ≤ 3/5**, take

    Kₚ = {(x,y) in [0,1]² | x+y ≤ 1+p}.

The normalized area law of Kₚ and of every invertible affine image of Kₚ admits a constant-sum coupling at **every integer n ≥ 3**. In particular one may take any linearly independent planar vectors r,s and any o, with the five vertices

    o,  o+r,  o+r+ps,  o+pr+s,  o+s.

[BevelAudit.middle_result](BevelAudit.lean) gives the pentagon conditions and the original Left to Solve probability-measure conclusion. Both orientations are included. This result is restricted to one family of affine shapes.

## How the proof works

Label the vertices A through E as listed, and in unit coordinates let (m,m) be the area centroid. The interpolation method uses the following sets of columns and their permutations, with an extra point in each column chosen to make its sum n(m,m).

| n | Initial letters of the columns | Representative tables |
|---|---|---|
| 3 | AC, AD, BE | [7](Mid3.lean) |
| 4 | ABD, ACE | [8](Mid4.lean) |
| 5 | ABCE, ABDE | [8](Mid5.lean) |

Each table has three columns and n rows. Interpolate the columns with the same uniform barycentric coordinates. This is the common-simplex method of [Grunspan](https://zenodo.org/records/25563853). Each row gives a triangle integral in the dual inequality. Pairing a table with its coordinate mirror reduces the number of distinct identities to check. [SymEdge.lean](SymEdge.lean) shows that a nonnegative table weight W and signed row coefficients cᵢ suffice when Dᵢ cᵢ=W for each signed doubled row area Dᵢ. The identity also handles zero area. The weighted circulation then has the required sign.

For p below the upper endpoint set

    p=(9+12t)/(20+20t),    t ≥ 0.

The certificates scale the whole polygon by a positive polynomial in t, so every coordinate is an integer polynomial. Each table has a nonnegative polynomial weight. The signed row contributions sum on each edge to a common positive polynomial times the required boundary coefficient. The resulting boundary inequality proves complete mixability by the compact marginal duality in this project.

[PolyVerify.lean](PolyVerify.lean) verifies integer polynomial products, sums and coefficient signs by kernel reduction. Coefficients are ordered from the constant upwards. Each sign test concerns the entire nonnegative ray. A numerical search followed by exact polynomial elimination supplied candidate lists. They enter the proof only as explicit data. The final verification needs neither that search nor an external algebra package.

[BevelTransport.lean](BevelTransport.lean) restores unit scale. The closedness argument uses the already verified polygon coordinates (1−p²,p,p(1−p),p), with explicit maps both ways, to include the upper endpoint. [MiddleFamily.lean](MiddleFamily.lean) combines the three counts by addition and transports the laws to all invertible affine images.

See [BevelAudit.lean](BevelAudit.lean) and the [replay instructions](README.md#reproduction). No claim of priority or platform acceptance is made.
