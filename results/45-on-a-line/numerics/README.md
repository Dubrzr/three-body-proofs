# The computation of result XLV

These programs prove the three statements (A), (B), (C) of Section 3 of the paper, with the library [CAPD](http://capd.ii.uj.edu.pl) (rigorous integration of differential equations, with interval arithmetic).

- `ligne.h`: the equations, in three sets of variables, and one passage of the light body.
- `I.cpp`: statement (A). `H.cpp`: statement (B). `F.cpp` and `G.cpp`: statement (C), for y ≤ 4 and y ≥ 4. Notation in the programs: `m` is m2, `l` is m3/m2.
- `taches.py` writes the list of the 1,955 tasks; each line is one command. `lance.sh` runs a part of the list. They ran on GitHub's machines, in 91 hours of computation in total.
- `results.txt`: the output of every task.
- `coverage.py`: reads `results.txt` and checks, with exact fractions, that the boxes cover everything which the paper needs. `python3 coverage.py results.txt` takes one second, and ends with `coverage : COMPLETE`.
- `tests`: the second program, in ordinary precision (`c3.h`, `dual.h`), which is not used in the proof. `tb.cpp` and `tac.cpp` try the statements at random, `X2.cpp` and `X3.cpp` compare the two programs, `croise.cpp` takes random states in the boxes of every task of `results.txt`, follows them with the second program, and checks that the values lie inside the bounds found by the rigorous one. `fig2.cpp` and `figure.py` draw the figure.

To run one task: install CAPD, then

    g++ -O2 -std=c++17 H.cpp -o H $(capd-config --cflags --libs)
    ./H 0.041 0.0455 0.04 0.06 1.1 1.14 -1.95 1.95 0.2585 0 1.945 0 9

To draw the figure: `./fig2 100 10 1 1000 690 .9 3.4 -1.8 1.8 300 0 > a0.txt` (and the same with a final `1`, for `a1.txt`), `./fig2 1 1 1 640 440 .3 5 -2.2 2.2 200 0 > b0.txt` (and `b1.txt`), then `python3 figure.py`.
