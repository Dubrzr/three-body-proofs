# Altered versions, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected the 29 versions below. The unchanged version, compiled in the same way, was accepted.

Changes in the statements and in the definitions (`Follow.v`):

| Change | Rejected in |
|---|---|
| The bodies push one another away | `Equals.v` |
| The bodies may collide | `Equals.v` |
| A mass may be zero | `Equals.v` |
| The road does not have to be closed | `Equals.v` |
| Only the first two bodies follow the road | `Equals.v` |
| Each body feels only the next one | `Equals.v` |
| The third mass is half of the others | `Equals.v` |
| The road starts again after two steps | `Equals.v` |
| The third body is ahead by one step only | `Equals.v` |
| The attraction may vanish at some distances | `Equals.v` |
| The attraction may be the same at two distances | `Equals.v` |
| With springs, the masses are 3, 4 and 6 | `Springs.v` |
| The masses 3, 4 and 5 follow one another under gravity | `Springs.v` |

Changes inside the proof:

| Change | Rejected in |
|---|---|
| The relation read backwards exchanges the two delays | `Renverse.v` |
| A wrong coefficient in the recurrence | `Renverse.v` |
| A function whose mean is zero is zero, even if it changes sign | `Renverse.v` |
| The coefficient 1 instead of 2 in the case where nothing moves | `Renverse.v` |
| The case of the coefficient -1 is forgotten | `Suivre.v` |
| The areal velocities are constant even for equal masses | `Suivre.v` |
| The comparison of two distances uses the wrong pair | `Suivre.v` |
| A wrong area for the equilateral triangle | `Suivre.v` |
| The function which separates the two cases does not separate them | `Suivre.v` |
| A wrong distance from a corner to the centre of mass | `Suivre.v` |
| Two aligned bodies with the same areal velocity are always at the same place | `Suivre.v` |
| A function may keep its sign even if it vanishes | `Suivre.v` |
| A periodic function cannot have a derivative which is never negative | `Suivre.v` |
| The spring is a little weaker | `Springs.v` |
| On the circle, the delays are a sixth of a lap | `Circle.v` |
| On the circle, the bodies turn too fast | `Circle.v` |

A rejected version is not always a false statement: it is a statement that this proof does not prove.
