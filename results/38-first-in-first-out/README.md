[All the results](../../README.md) | **XXXVIII. First in, first out** | [web page](https://dubrzr.github.io/three-body-proofs/results/38-first-in-first-out/)

# XXXVIII. First in, first out

**Read the paper: [Answers to seven questions on brake orbits](../15-seven-questions/paper/seven-questions.pdf)** (7 pages). This result is its Section 5.

**Three equal stars are released from rest. Each time they line up, write down the number of the one in the middle. If the list begins with three different numbers and then the second one comes back, for example 3, 2, 1, 2, then the fifth number is forced: it is always the first one, here 3.**

## Statement

Three equal masses in the plane (G = 1) start from rest, from a true triangle. Suppose that they line up at the times t₁ < t₂ < t₃ < t₄ < t₅, and at no other time up to t₅, with the bodies a, b, c, b, x in the middle, where a, b and c are the three different bodies. Then **x = a**.

Such starts exist: the proof contains one whose list begins with 3, 2, 1, 2, 3.

What the statement does not say:

- anything about starts with a collision of two bodies before the fifth alignment. The computation does follow them, by letting the two bodies bounce, but the final statement leaves them out;
- anything about other masses.

## The question

Sixth of the seven questions asked by Hristov, Hristova, Montgomery and Trettel on 18 December 2026 ([arXiv:2612.31057](https://arxiv.org/abs/2612.31057)): « Does every cylinder set from generation k give birth to at least two new cylinder sets in the next generation? » They answered: « Probably. »

A cylinder set gathers all the starts from rest whose lists begin with the same k numbers. For three equal masses, the answer is **no**. The starts whose list begins with 3, 2, 1, 2 form a non-empty open set, and all of them have the same fifth number. So this set of generation 4 gives birth to a single set in generation 5. Such starts are not rare: in a simulation of 100,000 triangles drawn at random, 23% of the lists begin with a, b, c, b, for one of the six orders of the three numbers.

## The reason

Stand on star 3 and look at the two others. An alignment with 1 in the middle is a moment when star 1 passes in front of star 2. An alignment with 2 in the middle is a moment when star 2 passes in front of star 1. So, **as long as stars 1 and 2, seen from star 3, turn around each other in the same direction, they take turns**: the numbers 1 and 2 alternate in the list.

Now let star 1 be the one that fell from farthest away. It takes part in two of these three rounds: with star 2, seen from star 3, and with star 3, seen from star 2. In our simulations, these two rounds never reverse before the fifth alignment when the list begins with 3, 2, 1, 2. Then the fifth number cannot be 2, because 1 must pass in between. It cannot be 1, because 3 must pass in between. Only 3 is left.

In formulas: let r₁, r₂, r₃ be the sides opposite to the three bodies and σ half the perimeter. The number aₖ = ±√(σ − rₖ) changes sign when body k is in the middle (these are Lemaître's variables). Let bₖ be its conjugate momentum, and L₃ = a₁b₂ − a₂b₁. When a₁ vanishes, its derivative is a positive multiple of b₁. So b₁ has opposite signs at two consecutive zeros of a₁. If a₂ does not vanish in between, L₃ = −a₂b₁ also has opposite signs at these two times, so L₃ vanishes in between. And L₃ = 0 means exactly that the velocity of star 3 points along the bisector of the angle at star 3.

What is proved, and what is not:

| | |
|---|---|
| As long as L₃ ≠ 0, the numbers 1 and 2 alternate | proved, in the lines above |
| L₂ and L₃ do not vanish before the fifth alignment, for lists that begin with 3, 2, 1, 2 | observed on 149,678 starts drawn at random, without exception. Not proved |
| After a, b, c, b comes a | proved for all the starts, by a computation checked by Coq |
| After a, b, c, a comes b | observed on 265,171 starts, without exception. Not proved |

## The idea of the proof

1. **A square of starts.** Up to scale and to the names of the stars, a start from rest is given by two numbers between 0 and 1.
2. **Three cases.** Let star 1 be the farthest one. For each start, one of these things happens: star 3 passes first, and passes again before any other star has passed twice; or stars 2 and 3 pass once each before star 1, then twice each before star 1 comes back; or three alignments go by without star 1. In each of the three cases, a list a, b, c, b, x with x ≠ a is impossible.
3. **A flight plan for each piece.** The square is cut into 1,891 rectangles. For each one, Coq follows all its starts at the same time, with polynomials and margins that contain the true motion, until the case is settled.
4. **Next to the triple collision.** Some starts send the three stars to the same point. Around them the computation would never end. The way out of a small neighbourhood of the triple collision is studied once and for all, in 193 pieces, and the flight plans which enter this neighbourhood stop there. There, the same three cases are used, with the stars in any order.

## Status

| | |
|---|---|
| Checked by Coq | yes: `premiere_entree_premiere_sortie` and `ce_debut_existe`, at the end of [`coq/Fin38.v`](coq/Fin38.v), from Newton's equations |
| Rests on | [XVI](../16-next-to-a-triple-collision): the engine which solves the equations with error bars, and the study of the neighbourhood of the triple collision ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Where | on GitHub's machines, on 29 December 2026: [the run, with its log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52527021670). The 408 files of flight plans ran in parallel |
| What must be trusted | Coq 8.18 and its usual axioms (real numbers, classical logic, choice, machine integers). For the long pieces only, also the compiler of the OCaml language, because they use `native_compute` |
| Second check | another program, without proof, follows 1,200,000 starts drawn at random. For 149,678 of them the list begins with 3, 2, 1, 2, and the next number is always 3 |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/Trois.v`](coq/Trois.v): Newton's equations, the alignments and the body in the middle. With the last lines of [`coq/Fin38.v`](coq/Fin38.v), these are the two files to read if you trust Coq.
- `coq/Regles.v`, `coq/Fin6.v`: the three cases, and why each of them forces the fifth number.
- [`coq/flight-plans.tar.xz`](coq/flight-plans.tar.xz): the flight plans, 408 files, 153 MB once unpacked. `verify.sh` unpacks them.
- [`coq/TAMPERING.md`](coq/TAMPERING.md): eight altered versions, all rejected.
- `coq/Tem6.v`, `coq/TemC6.v`: the start whose list begins with 3, 2, 1, 2, 3.
- [`numerics/`](numerics): the programs in C++ and Python which write the flight plans, and the simulations.

```
bash coq/verify.sh -j 4      # about 62 hours of processor time. Needs Coq 8.18 with its native compiler: see ../37-a-trio-that-never-separates/coq/native-coq.sh
```
