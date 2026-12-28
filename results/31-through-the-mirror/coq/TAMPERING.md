# Altered versions, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected the 31 versions below. The unchanged version, compiled in the same way, was accepted.

Changes in the statements and in the definitions (`Mirror.v`, `Angle.v` in the folder of result XXVIII, and `Triangles.v` in the folder of result XXVI):

| Change | Rejected in |
|---|---|
| The attraction decreases like 1/d^3 instead of 1/d^2 | `Absolu.v` |
| The energy forgets the attraction between two of the three stars | `Absolu.v` |
| The departure triangle is drawn in the past | `Final30.v` |
| The mirror: the image is twice as large | `Miroir33.v` |
| The mirror: the departure is exact | `Miroir33.v` |
| The mirror: the arrival is exact | `Miroir33.v` |
| The mirror: the energy may be zero | `Miroir33.v` |
| The mirror: the stars may have no mass | `Miroir33.v` |
| The mirror: the energy after is twice the energy before | `Miroir33.v` |
| Crossed triangles: only one of the two has less energy | `Miroir33.v` |
| Crossed triangles: less than twice the energy is enough | `Miroir33.v` |
| Crossed triangles: the energy forgets the third star | `Miroir33.v` |
| Crossed triangles: the star i may be the star j | `Miroir33.v` |
| Most pairs: all the pairs | `Plupart33.v` |
| Most pairs: the senses in which the velocities change are forgotten | `Plupart33.v` |
| Most pairs: one order of the three stars is enough | `Plupart33.v` |

Changes in the proof:

| Change | Rejected in |
|---|---|
| One corner of one detour is moved by one part in a hundred | `Lagr33.v` |
| One detour is said to cover twenty more degrees | `Lagr33.v` |
| Two of the ten detours are exchanged | `Angle33.v` |
| The small triangle turns over, and one kind of path is enough for all the angles | `Comp33.v` |
| A kind and its opposite: a quarter of a turn of the dial instead of half a turn | `Choc33.v` |
| No triple collision: also when the triangle keeps its sense near the collision | `Milieu33.v` |
| Two opposite kinds: only one of them has to go through its gates | `Coeur33.v` |
| Two gates: the crossed triangle may have five per cent more energy | `Echange33.v` |
| Two gates: the velocity of the wrong star | `Echange33.v` |
| Three gates: the sense of the second change of velocity is forgotten | `Mots33.v` |
| Three gates: a path may go through only two of them | `Trois33.v` |
| The mirror: the energy which is saved is a little larger than it is | `Miroir33.v` |
| The mirror: the three stars are always on the same side | `Miroir33.v` |
| The special cases are avoided even when a triangle is flat | `Strict33.v` |
| A condition which is only just true stays true when the triangles move a little | `Ouvert33.v` |
