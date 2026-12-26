# Altered versions, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected all the versions below. The unchanged version, compiled in the same way, was accepted.

Changes in the statement (`Fates.v`):

| Change | Rejected in |
|---|---|
| another law of attraction (1/r instead of 1/r²) | `Final20.v` |
| the body 3 attracts the body 1 ten per cent more | `Final20.v` |
| the energy is −1/15 instead of −1/16 | `AnyPastAnyFuture.v` |
| the angular momentum is 2 instead of 1 | `AnyPastAnyFuture.v` |
| hyperbolic: the final speed is at least 1 | `Final20.v` |
| hyperbolic: the final speed is zero | `Final20.v` |
| the body which leaves is one of the pair | `Final20.v` |
| bounded: the distances stay below 1 | `Final20.v` |
| oscillating: the bodies come back within a distance 1 | `Final20.v` |

Changes in the proof:

| Change | Rejected in |
|---|---|
| the two ends of the window are exchanged | `Chemin3.v` |
| the window is declared twice as narrow in r, or in p, than the one which is computed | `Depart.v` |
| the energy of the starts is changed by one hundred-thousandth | `Depart.v` |
| one coefficient of the equations of motion used by the computation is 11 instead of 12 | `Lift.v` |

Changes in the computation (the unchanged version answers `true`):

| Change | What happens |
|---|---|
| one of the 138 steps is left out | the check answers `false` |
| the window is three times wider in r | the check answers `false` |
| the window is three times wider in p | the check answers `false` |
| the body 3 starts from the height −141 instead of −142 | the computation stops on the way, because a step fails its own test |

This also happened without our wanting it: in the first version, the final test bounded its own rounding errors too roughly. The check answered `false` after five minutes, and we had to correct the test.

Some of these versions are rejected because the text of the proof no longer fits the statement, and not because a computation answers `false`. This does not show that the altered statement is false: it only shows that Coq does not let it through.
