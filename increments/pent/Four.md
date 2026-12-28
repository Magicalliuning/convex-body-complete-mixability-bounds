# Four copies from two opposite pairs of triangles

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. See [the project notes](README.md) for sources and reproduction. This result uses the author's earlier affine calibration and segment inequalities, included in the library modules from FourBasics through PentagonLevelEdge. The geometric criterion is in [FourCuts.lean](FourCuts.lean).

Take convex pentagon ABCDE in counterclockwise order. Choose X on AB, Y on BC and Z on CD with E+X+Y+Z equal to four times the area centroid. Require each triple of the four points E,X,Y,Z to be noncollinear. These four points form a quadrilateral. Each of its sides bounds a triangle with the intervening original vertex. The triangles may have area zero.

For points a,b,c,d in this order on the quadrilateral, let R be the union of the three sets of sums of points on two disjoint edges of the complete graph on a,b,c,d. For side ab and intervening vertex x, let u be an endpoint of ab and v an endpoint of cd. A fraction t in [0,1] is admissible if

    x + t u + (1−t) v belongs to R.

Use doubled areas throughout. For opposite sides ab and cd with intervening vertices x and y, one can charge an amount m from both triangles at cost m whenever x+y belongs to R. Otherwise take m = 0. Each remaining amount r can be paid at cost w ≥ 0 when r = wt with an admissible t. Zero remaining area may always be paid at zero cost.

**Sufficient condition.** If the total cost for the two opposite pairs is at most one quarter of the doubled area of the pentagon, its area law is four-completely mixable.

For a continuous dual test, make the affine correction fixed by the four face averages of the quadrilateral. The corrected loss vanishes on these faces. Opposite triangles satisfy a joint bound H when their apices sum into R, by averaging two additional rows along the corresponding segments. For a single triangle, its loss times t is bounded above by H. Weight these inequalities by the amounts above. The four sides together with the two faces of the quadrilateral give exactly the directed pentagon boundary, so the budget gives the required nonnegative integral. See `Fits.opposite`, `rim_decomposition` and `Cuts.four`. The predicate is sufficient only.

For the [unequal-centroid example](Transfer.md), cyclically start the pentagon at (0,0), then (3,0), (2,1), (0,2), (−4,1). Take the quadrilateral

    (−4,1), (2/3,0), (38/15,7/15), (0,2).

The two costs used in the proof are 7/10 and 49/27. Their sum is below 15/4. [FourExample.lean](FourExample.lean) verifies the exact segment identities for the fractions and all geometric conditions. The conclusion `Sample.four_and_five` uses the original joint-law predicate in both counts.
