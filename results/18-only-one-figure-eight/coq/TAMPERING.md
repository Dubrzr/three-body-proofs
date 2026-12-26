# Altered inputs, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected all the versions below.

Changes in the statement (`Statement9.v`, `TheFigureEight.v`):

| Change | Rejected in |
|---|---|
| another law of attraction (1/r instead of 1/r²) | `Huit7.v` |
| the attraction of one body on another is stronger by 1% | `Huit7.v` |
| at the crossing, the outer bodies no longer have the same velocity | `Huit7.v` |
| the centre of mass is no longer supposed to be at rest | `Huit7.v` |
| the bodies may be aligned in the second half of the arc | `Huit7.v` |
| at the end, the base of the triangle may be changing | `Huit7.v` |
| at the end, the apex may move in any direction | `Huit7.v` |
| lengths scaled by c² but times by c² instead of c³ | `Huit20.v` |
| uniqueness without the exchange of the outer bodies | `TheFigureEight.v` |

For two of these changes, more is known: the altered statement is false, and Coq checks it in [`NeededConditions.v`](NeededConditions.v). They are the exchange of the outer bodies, and the condition on alignments (without any condition, one twelfth and one quarter of the figure eight would both qualify).

Changes in the computation:

| Change | What happens |
|---|---|
| one rectangle is removed from the list, or moved by its own width | the check that they cover everything answers `false` |
| a tile of the map is declared to be outside of the domain although it is not | the same check answers `false` |
| the last square is made twice as narrow, which leaves a gap | the same check answers `false` |
| 24 certificates for rectangles which contain the eight, of four sizes and with several settings | all of them are refused, as they must be |
| the contraction is claimed to be stronger (3/5 instead of 9/10), or the matrix C has the wrong sign | the check answers `false` |
| the square used for the existence is moved away from the eight | the check answers `false` |
| one coefficient of the equations of motion used by the computation is changed (two versions) | `Huit5.v` |

Some of these versions are rejected because the text of the proof no longer fits the statement, and not because a computation answers `false`. This does not show that the altered statement is false: it only shows that Coq does not let it through.

The hypotheses are not empty: `the_figure_eight_exists` gives, for every period, a motion which satisfies all of them.
