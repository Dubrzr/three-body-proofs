# Altered versions, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected all the versions below. The unchanged version, compiled in the same way, was accepted.

Changes in the statement (`Machine.v`):

| Change | Rejected in |
|---|---|
| the machine may use any function, and not only the usual ones | `Boucle.v` |
| only the answers "yes" have to be right | `NoMethod.v` |
| only the answers "no" have to be right | `NoMethod.v` |
| a star leaves for ever from the start without answer | `NoMethod.v` |
| the machine always answers | `NoMethod.v` |
| a list contains all the starts without answer | `NoMethod.v` |
| the energy is −1/15 instead of −1/16 | `NoMethod.v` |
| the angular momentum is 2 instead of 1 | `NoMethod.v` |
| the distances stay below 1 | `NoMethod.v` |

The first three altered statements are false, for simple reasons. If any function were allowed, one function could hold the answer for every start. If only the answers "yes" had to be right, the machine which always says "no" would be allowed, and it always answers.

Changes in the proof:

| Change | Rejected in |
|---|---|
| the vertical speed of the body 3 at the start is one and a half times too large | `Arc.v` |
| one coefficient of the equations of motion is −2 instead of −3 | `Temps.v` |
| the two branches of the tree are the same | `Boucle.v` |
| the bound on the positions and the velocities is too small | `Boucle.v` |

Some of these versions are rejected because the text of the proof no longer fits the statement. This does not show that the altered statement is false: it only shows that Coq does not let it through.
