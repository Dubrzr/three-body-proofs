# Altered versions, all rejected

Each line below is one change made to one file, everything else being untouched. Coq rejected all eight. The unchanged version, compiled in the same way, is accepted.

| File | Change |
|---|---|
| `Fin38.v` | the fifth body is c, not a |
| `Fin38.v` | a and c may be the same body |
| `Fin38.v` | there may be other alignments between the fourth and the fifth |
| `Fin38.v` | the stars do not have to start from rest |
| `Fin38.v` | one file of flight plans for the starts is missing |
| `Fin38.v` | one file of flight plans for the triple collision is missing |
| `Trois.v` | the third star attracts the first one twice as much |
| `Regles.v` | in the first case, another star may already have passed twice |

For the changes made to `Fin38.v`, the flight plans were taken as granted, since they do not depend on this file. The log is at the end of [the run](https://github.com/Dubrzr/three-body-proofs/actions/runs/52527021670).
