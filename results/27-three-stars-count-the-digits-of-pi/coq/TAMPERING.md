# Altered versions, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected the 29 versions below. The unchanged version, compiled in the same way, was accepted.

Changes in the statements and definitions (`Meeting.v`, and `Bodies.v` for the first one):

| Change | Rejected in |
|---|---|
| The attraction decreases like 1/d³ instead of 1/d² | `Crossing.v` |
| The meeting is defined with twice the cruising speed | `HalfTurn.v` |
| The masses are forgotten in the angle between two shapes | `HalfTurn.v` |
| Half a turn is replaced by a quarter of a turn | `HalfTurn.v` |
| Half a turn: the energy may be zero | `HalfTurn.v` |
| Half a turn: the angles are added over all the times, and not only during the meeting | `HalfTurn.v` |
| Half a turn is even reached exactly | `Digits.v` |
| The light star is next to another one when their distance is small, without any comparison | `NeverMore.v` |
| The light star may visit the same star twice in a row | `NeverMore.v` |
| The price of a crossing is computed with a wrong mass | `NeverMore.v` |
| Never more: the centre of mass may move | `NeverMore.v` |
| Never more: even when n crossings cost less than half a turn | `NeverMore.v` |
| Always reached: even when n crossings cost more than half a turn | `Reached.v` |
| Always reached: with the precision 0 | `Reached.v` |
| Always reached: the energy of the motion is twice the energy which was chosen | `Reached.v` |
| The light star has the mass 1/cos(1/10ᵏ), without the −1 | `Digits.v` |
| The numbers are 4, 32, 315... instead of 3, 31, 314... | `Digits.v` |
| The light star never even reaches the number written with the digits of π | `Digits.v` |

Changes in the proof:

| Change | Rejected in |
|---|---|
| Half a turn: in the identity of Lagrange and Jacobi, the potential counts twice | `HalfTurn.v` |
| Half a turn: the angle ψ moves more slowly than it does | `HalfTurn.v` |
| Never more: the angle between the two kinds of visits is too big | `NeverMore.v` |
| Before a visit, one star goes in the wrong direction on the straight line | `Approche28.v` |
| The masses are not exchanged between two visits | `Visite28.v` |
| The change of the unit of time is wrong for the velocities | `Visite28.v` |
| From one leg to the next one, a visit is counted twice | `Trans28.v` |
| The past is glued to the future without reversing the velocities | `Joint28.v` |
| The ping-pong does not start at the right angle | `Reached.v` |
| π is irrational: one coefficient of the recurrence is 5 instead of 6 | `PiIrrational.v` |
| The first digits: 3142 instead of 3141 | `Digits.v` |
