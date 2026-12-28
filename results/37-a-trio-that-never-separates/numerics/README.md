The program that writes `coq/Etats4.v` and `coq/Dirs4.v`. It repeats the computation of Coq with the same whole numbers and the same roundings, with GMP. About half an hour with two cores.

```
g++ -O2 -pthread -o gen4 gen4.cpp -lgmpxx -lgmp && ./gen4 170 140 100 31
```

`dep400.txt`: the start of the periodic motion, with 400 binary digits. `lpas.txt`: the 496 time steps.
