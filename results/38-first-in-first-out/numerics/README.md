These programs are not part of the proof. Coq checks their results.

- `gen2.cpp`, with `pas.h`, `arbre.h`, `prog8.h`, `tm.h`, `ecrit.h`: writes the flight plan of a rectangle of starts. It repeats the computation of Coq with the same whole numbers and the same roundings, with FLINT, MPFR and GMP.
- `tube2.cpp`: the same thing for the way out of the triple collision (compile with `-DNV=4`).
- `mots5.cpp`: the first five numbers of a list, by simulation. It tells which of the three cases to try.
- `fifo.py`, `grand2.py`, `tube8.py`: cut the square and the tube into pieces, and call these programs.
- `assemble38.py`: chooses the cheapest set of pieces that covers everything, and writes the files `Cases*.v`, `Tube*.v` and `Fin38.v`.
- `rounds.cpp`, with `sys.h`: the simulation of the README. It draws starts at random, writes their first five numbers, and looks at the sign of the three rounds L₁, L₂, L₃.

```
g++ -O2 -std=c++17 -o rounds rounds.cpp && ./rounds 1200000 0 7      # less than two minutes
```
