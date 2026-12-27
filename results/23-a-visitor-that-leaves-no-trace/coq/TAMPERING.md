# Altered versions, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected all the versions below. The unchanged version, compiled in the same way, was accepted.

Changes in the statements (`Visitor.v`):

| Change | Rejected in |
|---|---|
| Two passages: energies which leave no speed to the visitor are allowed (h up to M²/2a instead of M²/4a) | `NoTrace.v` |
| Two passages: the good masses are said to be just below the critical mass, and not just above | `NoTrace.v` |
| Two passages: all the masses above the critical one are said to be good | `NoTrace.v` |
| Two passages: the critical mass is said to be smaller than M/10 | `NoTrace.v` |
| Two passages: the energy is h instead of −h | `NoTrace.v` |
| Two passages: the circle of the future is twice as large as the circle of the past | `NoTrace.v` |
| Two passages: the visitor finally goes away above the pair | `NoTrace.v` |
| Two passages: the visitor stops below the pair | `NoTrace.v` |
| Two passages: the visitor goes on rising after the stop | `NoTrace.v` |
| Two passages: the twins themselves, and not only the distances, are at the same places at the times −t and t | `NoTrace.v` |
| The attraction decreases like 1/d instead of 1/d² | `Newton23.v` |
| The angular speed on the circle is wrong | `NoTrace.v` |
| One passage: nothing is asked for the future of the pair | `Once.v` |
| One passage: nothing is asked for the past of the pair | `Once.v` |
| First passage: the twins are said to move apart | `Once.v` |

Changes in the proofs:

| Change | Rejected in |
|---|---|
| The pull of the visitor on the pair is halved in the equations | `Vis.v` |
| One coefficient of the equations used by the certified computation is −12 instead of −16 | `CertA.v` |
| The last ten steps of the certified computation are left out | `CertA.v` |
| The terms discarded in the products of polynomials are no longer counted in the error | `Pol3Q.v` |
| A visitor as heavy as a twin is said to leave for ever | `Faible.v` |
| The twins are said to get closer until the visitor is at the height −r/4, instead of −r/2 | `Premier.v` |
| The constant 16 in the lower bound of the speed of approach is replaced by 17 | `Premier.v` |
| The quantity which never decreases during the approach is changed | `Appr.v` |

Some of these versions are rejected because the text of the proof no longer fits the statement. This does not show that the altered statement is false: it only shows that Coq does not let it through.

One change is accepted, and this is normal: in the certified computation, a step may be made twice as long. The list of steps in `Cert3.v` is only a suggestion. For each step, Coq computes the errors again, and a longer step passes as long as the errors stay small enough for the conclusion.
