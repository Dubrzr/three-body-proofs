# Altered versions, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected the 28 versions below. The unchanged version, compiled in the same way, was accepted.

Changes in the statement and in the definitions (`Angle.v`, and `Triangles.v` in the folder of result XXVI):

| Change | Rejected in |
|---|---|
| The attraction decreases like 1/d³ instead of 1/d² | `Absolu.v` |
| The departure triangle is squashed instead of being turned | `Final30.v` |
| The departure triangle is the mirror image of the arrival triangle | `Final30.v` |
| The centre of mass of the triangle may move | `Final30.v` |
| The energy forgets the attraction between two of the three stars | `Absolu.v` |
| The triangle is turned by twice the angle | `Final30.v` |
| The departure is exact | `Final30.v` |
| The arrival is exact | `Final30.v` |
| The energy may be zero | `Final30.v` |
| One star may have no mass | `Final30.v` |
| The energy of the motion is twice the energy of the triangle | `Final30.v` |
| The departure triangle is drawn in the past | `Final30.v` |

Changes in the proof:

| Change | Rejected in |
|---|---|
| The tiny extra force pushes instead of pulling | `Base30.v` |
| The first path to which the others are compared is twice as cheap as it is | `Donnee30.v` |
| No triple collision: even when a side turns by up to two full turns | `Pastriple30.v` |
| The path starts with the right velocities: whatever the angle | `Debut30.v` |
| Near a near-collision, the cheaper path passes close to zero for free | `Corde30.v` |
| A near-collision costs one and a half times what it costs | `Creux30.v` |
| The two stars come out on the wrong side of the near-collision | `Rebond30.v` |
| The regularised equation: one sign is wrong | `Lc30.v` |
| To avoid a collision, the shift is made along the motion instead of across it | `Rate30.v` |
| Along a near-collision, the path is followed by a true motion with the error 0 | `Passage30.v` |
| A collision is avoided without any shift | `Rate30.v` |
| Two names are exchanged without turning the third root | `Permab30.v` |
| From one near-collision to the next, the time which is gained is eight times too long | `Etapes30.v` |
| The stars go away for ever from a distance which is not large enough | `Infini30.v` |
| The past is built without reversing the velocities | `Coeur30.v` |
| To change the energy, the distances are not scaled like the speeds require | `Final30.v` |

A version can be rejected for a simple reason: a step of the proof does not fit the new statement any more. So these tests do not show that each altered statement is false. They show that Coq does read the definitions, the statement and the steps, and that none of these changes goes unnoticed.
