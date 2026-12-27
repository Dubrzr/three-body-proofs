# Altered versions, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected the 33 versions below. The unchanged version, compiled in the same way, was accepted.

Changes in the statements and definitions (`Triangles.v`):

| Change | Rejected in |
|---|---|
| The attraction decreases like 1/d instead of 1/d² | `Absolu.v` |
| The triangle of departure must be reached in the direction which was chosen, without any rotation | `Deux26.v` |
| The triangle of departure must be reached exactly, whatever it is (tolerance 0) | `Final27.v` |
| All the triangles are reached, and not only the neighbours of B′ | `Final27.v` |
| The two triangles may have different energies | `Final27.v` |
| The energy may be zero or negative | `Final27.v` |
| One of the three masses may be zero | `Final27.v` |
| Two of the stars may have the same final velocity | `Paire.v` |
| At the end of the statement, one of the stars is twice as heavy | `Final27.v` |
| The energy of the motion is twice the energy of the triangles | `Deux26.v` |
| The past and the future both draw the triangle A | `Deux26.v` |
| The centre of mass of a triangle is not at rest | `Deux26.v` |
| Turning a triangle also deforms it (one sign changed) | `Deux26.v` |
| From an equilateral triangle to a line: the star is at one third of the way, and not in the middle | `Fin26.v` |
| Two encounters: the first one may be head-on, or may not turn anything | `Deux26.v` |
| Two encounters: the star which is far away may change its velocity during the first one | `Deux26.v` |
| Two encounters: the three velocities may be in line between the two encounters | `Deux26.v` |

Changes in the proof:

| Change | Rejected in |
|---|---|
| One coefficient of the equations of motion is 2 instead of 1 | `Flot26.v` |
| Theorem of Poincaré and Miranda: on one side of the cube, the sign is wrong | `Miranda.v` |
| The triangle in the middle: the condition on the masses is two times weaker | `Couvre.v` |
| The direction in which two stars leave each other after a near-collision is wrong | `Cote2.v` |
| The centre of mass of a pair is computed with the wrong mass | `Passage26.v` |
| The triangle between the two encounters has the wrong angle | `Milieu.v` |
| The change of scale does not follow Kepler's third law | `Echelle.v` |
| Among the accidents to avoid, one is always present | `Couvre.v` |
| Ping-pong: one step of the sequence of speeds is wrong | `Suite27.v` |
| Ping-pong: the light star does not come back in the direction of the mirror image | `Rebond27.v` |
| Ping-pong: the masses are not exchanged after an encounter | `Chaine27.v` |
| Ping-pong: the number of encounters is chosen with a weaker inequality on the sphere of shapes | `Angles27.v` |
| Ping-pong: another function takes the place of the arc sine | `Angles27.v` |
| The distance between the two points of the light star, on the sphere of shapes, is computed with the wrong mass | `Toutes27.v` |
| Going back in time does not change the sign of one of the velocities | `Joint27.v` |
| The three stars are renumbered in a wrong way | `Final27.v` |
