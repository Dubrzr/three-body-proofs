# Altered versions, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected the 33 versions below. The unchanged version, compiled in the same way, was accepted.

Changes in the statement and in the definitions (`ExactMirror.v`, and `Triangles.v` in the folder of result XXVI):

| Change | Rejected in |
|---|---|
| The attraction decreases like 1/d^3 instead of 1/d^2 | `Absolu.v` |
| The energy forgets the attraction between two of the three stars | `Absolu.v` |
| The image in the mirror is twice as large | `Mots35.v` |
| The mirror is replaced by a rotation | `Mots35.v` |
| The departure is drawn in the past | `Exact35.v` |
| The departure is the same triangle as the arrival | `Exact35.v` |
| The arrival is exactly A (the tolerance is 0 instead of η) | `Exact35.v` |
| The tolerance η may be zero | `Exact35.v` |
| The first star may have no mass | `Exact35.v` |
| The energy may be zero | `Exact35.v` |
| The energy of the motion is twice the energy of the triangle | `Exact35.v` |
| The motion is symmetric in the mirror itself, instead of the line at right angles | `Exact35.v` |
| The future is the same as the past, without any reflection | `Exact35.v` |

Changes in the proof:

| Change | Rejected in |
|---|---|
| A triangle which is not flat, and a corner on the mirror: no need to move it | `Hors35.v` |
| A flat triangle: only the star 2 is turned, and the two others stay | `Exact35.v` |
| The area of the triangle: one coefficient of the equation is 3 instead of 4 | `Aire35.v` |
| The detour: one of its points is moved by one per cent | `Concu35.v` |
| The detour saves one per cent more | `Detreel35.v` |
| The detour is good in a larger half-plane | `Detreel35.v` |
| The price near a triple collision is one per cent higher | `Bas35.v` |
| No triple collision, even for a flat triangle | `Fini35.v` |
| The cheapest motion is the cheapest one for all the starts, not only from the line | `Coin35.v` |
| The star 2 may start between the two others | `Depart35.v` |
| The star 2 goes to the wrong side | `Calib35.v` |
| At the start, the star 0 does not move at all with respect to the star 1 | `Var35.v` |
| Half of the way costs one third of the price | `Corde35.v` |
| Near a collision of two stars, the comparison with the path in which they exchange their places is forgotten | `Loin35.v` |
| Two stars stay at the distance y^2/2 instead of y^2/64 | `Loin35.v` |
| The size of the triangle grows faster than it does | `Gros35.v` |
| The star 2 cannot start near another star either | `Symdep35.v` |
| The symmetric start near a collision has the wrong speed | `Cible35.v` |
| Two stars may start at any distance, and the true motion still follows | `Eject35.v` |
| The motion is its own past | `Coeur35.v` |

A change is rejected in the first file which cannot be compiled any more. It is not always the file which was changed.
