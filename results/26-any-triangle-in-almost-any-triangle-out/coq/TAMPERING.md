# Altered versions, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected the 24 versions below. The unchanged version, compiled in the same way, was accepted.

Changes in the statements and definitions (`Triangles.v`):

| Change | Rejected in |
|---|---|
| The attraction decreases like 1/d instead of 1/d² | `Absolu.v` |
| The triangle of departure must be reached in the direction which was chosen, without any rotation | `Paire.v` |
| The triangle of departure must be reached exactly, whatever it is (tolerance 0) | `Fin26.v` |
| All the triangles are reached, and not only the neighbours of B′ | `Fin26.v` |
| The two triangles may have different energies | `Fin26.v` |
| The energy may be zero or negative | `Fin26.v` |
| Two of the stars may have the same final velocity | `Fin26.v` |
| At the end of the statement, one of the stars is twice as heavy as the others | `Fin26.v` |
| The energy of the motion is twice the energy of the triangles | `Paire.v` |
| The past and the future both draw the triangle A | `Paire.v` |
| The centre of mass of a triangle is not at rest | `Paire.v` |
| Turning a triangle also deforms it (one sign changed) | `Paire.v` |
| From an equilateral triangle to a line: the star is at one third of the way, and not in the middle | `Fin26.v` |
| Two encounters: the first one may be head-on, or may not turn anything | `Deux26.v` |
| Two encounters: the star which is far away may change its velocity during the first one | `Deux26.v` |
| Two encounters: the three velocities may be in line between the two encounters | `Deux26.v` |

Changes in the proof:

| Change | Rejected in |
|---|---|
| One coefficient of the equations of motion is 2 instead of 1 | `Flot26.v` |
| Theorem of Poincaré and Miranda: on one side of the cube, the sign is wrong | `Miranda.v` |
| The lemma of plane geometry is used with a square which is too big | `Couvre.v` |
| The direction in which two stars leave each other after a near-collision is wrong | `Cote2.v` |
| The centre of mass of a pair is computed with the wrong mass | `Passage26.v` |
| The triangle between the two encounters has the wrong angle | `Milieu.v` |
| The change of scale does not follow Kepler's third law | `Echelle.v` |
| Among the accidents to avoid, one is always present | `Couvre.v` |
