# Altered versions, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected the 30 versions below. The unchanged version, compiled in the same way, was accepted.

Changes in the statements and in the definitions (`AnyPair.v`, `Angle.v` in the folder of result XXVIII, and `Triangles.v` in the folder of result XXVI):

| Change | Rejected in |
|---|---|
| The attraction decreases like 1/d^3 instead of 1/d^2 | `Absolu.v` |
| The energy forgets the attraction between two of the three stars | `Absolu.v` |
| The departure triangle is drawn in the past | `Final30.v` |
| The two triangles go round in opposite senses | `Final31.v` |
| Three stars which have names, and any two triangles, whatever their senses | `Final31.v` |
| The energy of B is twice the energy of A | `Final31.v` |
| The departure is exact | `Final31.v` |
| The arrival is exact | `Final31.v` |
| The energy may be zero | `Final31.v` |
| The stars may have no mass | `Final31.v` |
| Identical stars: nobody has to exchange its corner | `Final31.v` |
| The area forgets one of its two products | `Final31.v` |

Changes in the proof:

| Change | Rejected in |
|---|---|
| The lift of a triangle: one sign is wrong | `Spin31.v` |
| The gate: the largest of the three changes of velocity is allowed too | `Coupe31.v` |
| The gate: the condition on the changes of velocity is forgotten | `Calib31.v` |
| The gate: only one of the two pairs of stars is watched | `Topo31.v` |
| Crossing a half-line: the wrong side | `Traverse31.v` |
| One corner of one detour is moved by one part in a hundred | `Lagr31.v` |
| One detour is said to cover twenty more degrees | `Lagr31.v` |
| The detours are ten times better than they are | `Choc31.v` |
| The whole way around the triple collision is much cheaper than it is | `Comp31.v` |
| No triple collision: also when the path must come back to the same kind | `Niveau31.v` |
| A mirror image flips the wrong side | `Pli31.v` |
| Near a near-collision, the cheaper path may change its kind | `Cordes31.v` |
| Two names are exchanged without changing the lift | `Permab31.v` |
| The path starts with the right velocities, even if the gate is at zero distance | `Suite31.v` |
| The calibration gives more than it gives | `Evene31.v` |
| The kind which is chosen may be one of the two bad ones | `Classe31.v` |
| The special cases are avoided even for two flat triangles | `Generic31.v` |
| To change the masses, the times are not scaled like the distances | `Final31.v` |
