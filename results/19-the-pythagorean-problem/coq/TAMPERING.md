# Altered inputs, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected all the versions below. The unchanged version, compiled in the same way, was accepted.

Changes in the statement (`Statement19.v`, `Fin19.v`):

| Change | Rejected in |
|---|---|
| another law of attraction (1/r instead of 1/r²) | `Newton19.v` |
| the first mass is 3.1 instead of 3 | `Newton19.v` |
| the body 4 starts at −2.01 instead of −2 | `Unic19.v` |
| the bodies start with a small velocity | `Unic19.v` |
| the bodies 4 and 5 exchange their corners | `Unic19.v` |
| the body 4 leaves, instead of the body 3 | `Fin19.v` |
| the pair stays within 1/2 instead of 3/2 | `Fin19.v` |
| the farewell is dated from 60 instead of 63 | `Fin19.v` |
| the body 3 leaves at a speed of 3 instead of 2 | `Fin19.v` |
| uniqueness without the same start | `Fin19.v` |

Changes in the computation. The first five were tried on the first twenty steps, for which the unchanged version answers `true`:

| Change | What happens |
|---|---|
| one step is longer by one thousandth | the check answers `false` |
| one step is left out | the check answers `false` |
| the starting cube is moved by ten times its half-width | the check answers `false` |
| the final cube is moved by ten times its half-width | the check answers `false` |
| the final cube is made twice as small | the check answers `false` |
| one coefficient of the equations of motion used by the computation is changed (two versions) | `Champ2.v` |
| the bound of the pull of the pair on the body 3 is lowered from 24 to 20 | `Fuite2.v` |

This also happened without our wanting it: with a cube a little too narrow at the end of the fifth piece, the check of this piece answered `false`, and we had to widen the cube.

Some of these versions are rejected because the text of the proof no longer fits the statement, and not because a computation answers `false`. This does not show that the altered statement is false: it only shows that Coq does not let it through.
