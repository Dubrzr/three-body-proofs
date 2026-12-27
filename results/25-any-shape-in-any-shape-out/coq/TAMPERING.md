# Altered versions, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected the 22 versions below. The unchanged version, compiled in the same way, was accepted.

Changes in the statements and definitions (`AnyShape.v`):

| Change | Rejected in |
|---|---|
| The third body may be twice as heavy as a twin | `Scatter.v` |
| The third body may have no mass | `Scatter.v` |
| A larger angular momentum is allowed (256 instead of 512) | `Scatter.v` |
| The angular momentum may be zero | `Scatter.v` |
| The energy may be zero or negative | `Scatter.v` |
| The twins of the triangles which are asked for may stay together (V = 0) | `Scatter.v` |
| The two triangles may have different energies | `Scatter.v` |
| The triangle of departure is upside down | `Scatter.v` |
| The twins must leave in the same horizontal direction as they came | `Scatter.v` |
| The twins go away twice as fast as they should | `Infini25.v` |
| The attraction decreases like 1/d instead of 1/d² | `Newton25.v` |
| The angular momentum is that of one twin only | `Infini25.v` |
| From an equilateral triangle to a line: the third body ends on one of the twins, and not in the middle | `Scatter.v` |

Changes in the proof:

| Change | Rejected in |
|---|---|
| One coefficient of the equations used by the certified computation is −7 instead of −8 | `Cellule.v` |
| The first piece of the second part of the edge is followed only half of the way | `CertW.v` |
| The last pieces are said to cover the masses up to 1.2 | `CertW.v` |
| The energy left to the third body is not compared with the right number | `Fuite25.v` |
| The size of the trio is said to be more convex than it is | `Asy.v` |
| On one of the four sides of the edge, the sign is changed: the turn is no longer complete | `Damier.v` |
| Only two colours are used on the chessboard | `Damier.v` |
| The bounce starts from another place | `Route.v` |
| Some rounding errors are not counted in the inverse of the square root | `Cellule.v` |
