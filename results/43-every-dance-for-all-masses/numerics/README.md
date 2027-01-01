# The computations of result XLIII, part II

They prove that a certain orbit exists, for all masses. Every rounding error is bounded: the programs work with directed rounding, and they print a line only when every inequality is strictly true. Coq does not check them.

## What each program proves

| Program | Statement of the paper | Time |
|---|---|---|
| `programs/walls.cpp` | Lemma 4: an orbit which touches one of the two walls leaves | 1 second |
| `programs/encounter.cpp` | Lemma 5: a close encounter of the two light bodies ends below the lower wall | 9 minutes |
| `programs/inequalities.cpp` | the small inequalities of Lemmas 6 and 9 | 1 second |
| `programs/level.cpp` | Lemma 7: the level at the first alignment | 5 seconds |
| `programs/start.cpp` | Lemma 8: the arcs of orbits, for 1/8192 <= m <= 3/64 | 22 hours |
| `programs/tiny.cpp` | Lemma 9: the same for \|m\| <= 1/8192 | 10 minutes |
| `programs/heavy.cpp` | Lemma 10: all the other masses | 322 hours |

The times are for one core of an ordinary processor. The long programs read a list of cells, one on each line, so the work is easy to share.

The common files are `poly.h` (intervals, polynomials with a remainder), `field.h` and `system.h` (Newton's equations in regular coordinates), `flow.h` (the integration), `error.h` (the distance to the true solution), `unstable.h` (the unstable manifold of the equilateral triangle), `neck.h` (the region around an alignment) and `pilot.h` (ordinary computations which only choose what to try, and prove nothing).

## To run them

On Linux, with g++ and a processor which has the AVX2 instructions:

```
cd programs
F="-O3 -march=native -frounding-math"
g++ $F walls.cpp        -o walls        && ./walls .9 .07
g++ $F inequalities.cpp -o inequalities && ./inequalities
g++ $F level.cpp        -o level        && ./level
g++ $F encounter.cpp    -o encounter    && ./encounter .9 1 && ./encounter .9 -1
G="$F -DDEG=5 -DKT=16"
g++ $G start.cpp -o start && ./start n=8 h=5 < ../results/start_cells.txt > start.txt
g++ $G tiny.cpp  -o tiny  && ./tiny n=4 h=3 T=15.5 m=0.0001220703125 < ../results/tiny_cells.txt > tiny.txt
g++ $G heavy.cpp -o heavy && ./heavy t=9000 < ../results/heavy_cells.txt > heavy.txt
```

The number `t` is the time allowed for one cell, in seconds. It was too short for six cells of the last list. We gave them again to the same program, cut in smaller rectangles.

To look at a few masses only, give a short list. For instance this asks for the masses 1, 0.72 and 0.72 times 0.61, with a small margin around them, and takes ten seconds:

```
echo "0.72 0.002 0.61 0.002" | ./heavy
```

In the output, a line `OK m dm rho drho ...` is a certified rectangle: the statement is proved for all the masses 1, m2, m3 with |m2 - m| <= dm and |m3/m2 - rho| <= drho. `FAIL` means failure. There is no such line in the files of the folder `results`.

## Do the rectangles cover all the masses?

A separate program answers, with exact fractions:

```
cd results
python3 cover.py start.txt.xz 1/8192 3/64
python3 cover.py heavy.txt.xz 3/64 1
```

Both answers are `ALL COVERED`. The 258 lines of `tiny.txt.xz` are intervals of m3/m2, and together they cover everything from 0 to 1.

`bash short_checks.sh` runs this check, and the three short programs, in about one minute.

## Other tests

- `tests/walls_random.py`, `tests/level_numeric.py`, `tests/small_inequalities.py`: the same inequalities with the formulas as they are printed in the paper, in ordinary precision, at millions of random points.
- `tests/almost_zero.py`: the estimates of Lemma 9 on solutions of Newton's equations.
- `programs/straddle.cpp`: for 40 random pairs of light bodies, the orbit which stays between the walls, followed until the alignment.
- `tests/closed_dance.cpp`: a periodic solution without rotation for the masses 1, 0.6 and 0.35, built as in Section 2 of the paper and closed with more than 20 digits. It writes 212122221212321212222121 in one period, and 32 remains when equal neighbours are erased.
- `check/independent.cpp`: an independent proof of Proposition 2 for given masses, with other coordinates and with the library [CAPD](https://github.com/CAPDGroup/CAPD). It is less precise. It succeeded for 254 random pairs of masses out of 512 (`check/random_masses.txt.xz`), and it does not conclude for the others.
