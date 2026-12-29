[All the results](../../README.md) | **XXXVII. The trio that never separates** | [web page](https://dubrzr.github.io/three-body-proofs/results/37-a-trio-that-never-separates/)

# XXXVII. The trio that never separates

**Three stars with masses 8, 12 and 15 are released from rest. Two of them have a fixed place, and you choose where to drop the third one. In simulations, one of the three nearly always ends up being thrown out. Yet there is a whole region of choices, with a non-zero area, for which nobody ever leaves and nobody ever collides.**

**Read the paper: [Answers to seven questions on brake orbits](../15-seven-questions/paper/seven-questions.pdf)** (7 pages).

## Statement

Three bodies in the plane, with masses 8, 12 and 15 (G = 1). Body 1 is at (0, 0), body 2 at (a, 0), body 3 at (x, y), and all three are at rest at time 0.

There are three numbers a, R > 0 and c > 0 with the following property. Call (x, y) *good* when the motion exists for all times, past and future, and the three mutual distances always stay between 1/R and R. Then the set of good points does not have area zero: whenever countably many squares cover it, their total area is at least c.

What the statement does not say:

- how large c is. It is certainly tiny;
- whether a given point is good. The proof shows that there are many good points, without naming one;
- anything about other masses, or about a push out of the plane.

## The question

Fourth of the seven questions asked by Hristov, Hristova, Montgomery and Trettel on 18 December 2026 ([arXiv:2612.31057](https://arxiv.org/abs/2612.31057)): do almost all the starts from rest end with an escape? They expected a no when the masses allow a linearly stable periodic motion, and probably a yes for equal masses.

For the masses 8, 12 and 15, the answer is no: the good points never escape, and they do not have area zero. For equal masses, the question is still open.

## What was known

- The general reason is the theory of Kolmogorov (1954), Moser (1962) and Arnold (1963), called KAM. Near a periodic motion which is stable to first order, most motions stay close to it for ever, provided that two conditions hold: its rhythms are not in a simple ratio, and they change with the size of the oscillation.
- KAM theorems have been proved in another proof assistant, Lean, since October 2026 (for instance [KAM-dev](https://github.com/scottnarmstrong/KAM-dev)). Ours is not the first one.
- In December 2026, KAM stability was established with the help of a computer for other three-body motions, in space ([arXiv:2612.37210](https://arxiv.org/abs/2612.37210)).
- For motions released from rest, we have found nothing earlier. The usual theorem says nothing about them: the starts from rest form a slice of zero volume among all the starts, and a slice can miss a set of positive volume.

## The idea of the proof

1. **The heart of the region.** The periodic motion of result [XV](../15-seven-questions) goes from rest to rest for ever, and to first order small disturbances do not grow. That result is about infinitely small disturbances. Here they are real ones, and the promise is for ever.
2. **Four numbers.** Up to a rotation and a change of scale, a motion close to this one is described by four numbers, read each time the distance between stars 1 and 2 stops growing or shrinking. One lap becomes a map from four numbers to four numbers.
3. **The computation.** Coq follows the periodic motion in 496 steps with whole numbers of about 120 digits, each with a margin which contains the true value. It also follows, up to third order, how neighbours move away along twenty directions. The result is 240 numbers.
4. **The test.** From these numbers, Coq checks the two conditions of the theory: no simple ratio between the two rhythms up to order four, and rhythms which do change with the size of the oscillation.
5. **For ever.** A version of the KAM theorem, proved here for the starts from rest, thanks to the fact that a motion released from rest is the same in the past and in the future. If the test passes, then for a set of starts of non-zero area, the four numbers stay small at every lap.
6. **Lap after lap.** The laps are put end to end. Each one comes with its own scale, and the conservation of energy prevents the scale from drifting.

## Status

| | |
|---|---|
| Checked by Coq | yes: `theoreme`, at the end of [`coq/Total4.v`](coq/Total4.v), from Newton's equations. Seven [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [XV](../15-seven-questions): the existence of the periodic motion and the calculator, compiled again with twice as many digits ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Where | on GitHub's machines, on 28 December 2026: [the run, with its log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52347878358). The sixteen long pieces ran in parallel |
| What must be trusted | Coq 8.18 and its usual axioms (real numbers, classical logic, choice, machine integers). For the sixteen long pieces only, also the compiler of the OCaml language, because they use `native_compute` |
| Second check | another program, in C++, makes the same computation with the same whole numbers, digit for digit |
| Reviewed by a specialist | no |
| New | the proof, as far as we know. The authors of the question expected this answer, and they named the theory which gives it (KAM) |

## Files

- [`coq/Enonce.v`](coq/Enonce.v): the statement, with [`coq/Statement15.v`](coq/Statement15.v) for Newton's equations. The two files to read if you trust Coq.
- `coq/Kam1.v`, `coq/Kam2.v` and the files they use: the KAM theorem. `coq/Theo.v`: the same, for a map known through its expansions along twenty directions. `coq/Juge.v`: the test.
- `coq/Chemin.v`: from the four numbers to a motion for all times. `coq/Fin37.v`: from this motion to the statement.
- `coq/W4_1.v` to `coq/W4_16.v`: the long computation, in sixteen pieces of 31 steps. `coq/Etats4.v` and `coq/Dirs4.v`: the values at the cuts.
- [`numerics/`](numerics): the program in C++ which writes these values.

```
bash coq/verify.sh -j 4      # about 24 hours of processor time. Needs Coq 8.18 with its native compiler: see coq/native-coq.sh
```
