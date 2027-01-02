# Programs of result XLVI

`bash run.sh` compiles and runs everything; the outputs are in `results.txt`.

| file | what it does | role |
|---|---|---|
| `inequality.cpp` (with `q.h`, `ex.h`, `iv.h`) | proves Q < -0.03 on the whole box of Section 8, with interval arithmetic | proof (also done inside Coq) |
| `tests.cpp` (with `flow.h`) | tries Lemmas 2, 4, 5, 6, 7 on random starts, in ordinary arithmetic | control |
| `orbits.cpp` (with `flow.h`) | finds the periodic motion of each periodic sequence, and its multiplier | control |
| `figure.cpp`, `figure.py` | the figure of the paper | figure |

`flow.h` was written separately from the other programs and uses other variables.
The logarithms of the multipliers given by `orbits` for Z = 2 agree with the table of the chapter on helium of [Chaos: Classical and Quantum](https://www.chaosbook.org/chapters/helium.pdf), where S is written 0 and X is written 1.
