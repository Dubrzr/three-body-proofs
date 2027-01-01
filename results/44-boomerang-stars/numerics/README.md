# Programs

| file | what it does | how |
|---|---|---|
| `lemma2.cpp` | Lemma 2 of the paper, for all eccentricities in [0, 1] | own interval arithmetic: `g++ -O2 -frounding-math lemma2.cpp -o lemma2 && ./lemma2 400 2000` |
| `lemma2_capd.cpp` | the same, with the library CAPD | `./lemma2_capd 200` |
| `equal_masses_capd.cpp` | three equal masses, e = 1/2: two motions coming from infinity which escape after 2 and 3 returns | `./equal_masses_capd 0.6007 -0.2369 0.4001 -0.8055` |
| `tests/test1.cpp` | test of the argument on paths of starts, Sitnikov's problem | not used in the proof |
| `tests/test2.cpp` | the same for the isosceles problem | not used in the proof |
| `tests/test3.cpp` | the same for the planar restricted problem. The argument only speaks of long trips: here longer than 40 periods for a mass ratio of 0.1 and J = 1.8, than 100 periods for a mass ratio of 0.3 and J = 2. Shorter trips can change their length, and the program sees it | not used in the proof |
| `tests/carte.cpp`, `cellules2.cpp`, `figure.py` | the figure of the paper | not used in the proof |

Expected output: margins 1.629 and 1.568 for `lemma2`, 1.628 and 1.555 for `lemma2_capd` (they only have to be positive), then "returns before the escape: 2" and "3".
