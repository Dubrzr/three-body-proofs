# Altered versions, all rejected

To test the proof, we changed it on purpose and compiled it again. Coq rejected all the versions below. The unchanged version, compiled in the same way, was accepted.

| File | Change |
|---|---|
| `Bodies.v` | the group is no longer supposed to be bounded (this is false: Moeckel's motions always stay above) |
| `Bodies.v` | the border is U = 3h instead of U = 2h |
| `Bodies.v` | the attraction decreases like 1/d instead of 1/d² |
| `Bodies.v` | the bodies repel one another |
| `Bodies.v` | the energy is h instead of −h |
| `Bodies.v` | "nobody stays below" is replaced by "nobody stays above" |
| `Bodies.v` | the group is said to cross again and again in all cases, and never to settle |
| `Bodies.v` | the masses may be zero or negative |
| `Bend.v` | a curve which never bends downwards and stays above a level is said to be flat |
