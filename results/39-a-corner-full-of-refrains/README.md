[All the results](../../README.md) | **XXXIX. A corner full of refrains** | [web page](https://dubrzr.github.io/three-body-proofs/results/39-a-corner-full-of-refrains/)

# XXXIX. A corner full of refrains

**Three stars with masses 8, 12 and 15 are released from rest. Two of them have a fixed place, and you choose where to drop the third one. For some choices, the whole dance starts again from the beginning, exactly, for ever, like a refrain. These choices are packed so tightly that, together with the points they approach, they fill a non-zero area.**

**Read the paper: [Answers to seven questions on brake orbits](../15-seven-questions/paper/seven-questions.pdf)** (7 pages). This result is its Section 3.

## Statement

Three bodies in the plane, with masses 8, 12 and 15 (G = 1). Body 1 is at (0, 0), body 2 at (1, 0), body 3 at (x, y), and all three are at rest at time 0.

Call (x, y) a *refrain* when the motion exists for all times without collision and is periodic: after some time T > 0, the three positions and the three velocities are exactly the same again.

Then the closure of the set of refrains, which means the refrains and all their limits, does not have area zero. There is a number c > 0 such that, whenever countably many squares cover this closure, their total area is at least c.

What the statement does not say:

- how large c is. It is certainly tiny;
- that the refrains themselves have an area. They very probably do not: the claim is about them and their limits;
- anything about other masses.

## The question

Fifth of the seven questions asked by Hristov, Hristova, Montgomery and Trettel on 18 December 2026 ([arXiv:2612.31057](https://arxiv.org/abs/2612.31057)): does the closure of the starts of the periodic brake orbits have a positive measure? Their comment was that nobody knows, but that the pictures suggest a yes.

For the masses 8, 12 and 15, the answer is yes. For equal masses, the question is still open.

## What was known

- Result [XXXVII](../37-a-trio-that-never-separates) gives, for the same masses, a set of starts from rest which has an area and where the trio stays together for ever. These motions never quite repeat themselves: they wind for ever around a torus.
- Among all motions, not only those released from rest, this was known. Conley and Zehnder proved in 1983 that near a typical stable equilibrium of a Hamiltonian system, the periodic motions have a closure of positive measure (*An index theory for periodic solutions of a Hamiltonian system*, in Geometric dynamics, pages 132 to 145). But the starts from rest form a slice of zero volume among all the starts, and we have found nothing earlier about them.

## The idea of the proof

1. **Start from a trio that never separates.** Take one of the starts of result XXXVII. Its motion follows two rhythms which never agree exactly. But one can wait for a number N of laps after which both rhythms are almost back at their starting point, as closely as one wants.
2. **Close the loop.** Then move the start a little, by less than a constant divided by N, so that after N laps the three stars stop again, exactly. All the N laps are sought at the same time: 2 + 4N equations with 2 + 4N unknowns. The theorem of Poincaré and Miranda, the analogue in any dimension of the intermediate value theorem, gives a solution.
3. **Stopping means starting again.** A motion which stops goes back along the same path. It then comes back to the start, stops, and repeats for ever.
4. **Everywhere.** So each start of result XXXVII is a limit of refrains. Those starts have an area, hence the closure of the refrains has one too.

The delicate step is the second one, because the errors of all the laps add up. Next to a torus of result XXXVII they add up slowly, in proportion to the number of laps, and not exponentially. A move of size 1/N at the start is then enough, however large N is.

## Status

| | |
|---|---|
| Checked by Coq | yes: `question_5_yes`, at the end of [`coq/Total39.v`](coq/Total39.v), from Newton's equations. Nine [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [XXXVII](../37-a-trio-that-never-separates), [XXVI](../26-any-triangle-in-almost-any-triangle-out): the whole proof of XXXVII: the KAM theorem, the long computation along the stable motion, and the passage from four numbers to a real motion. From XXVI, the theorem of Poincaré and Miranda in any dimension ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Where | on GitHub's machines, on 29 December 2026: [the long pieces](https://github.com/Dubrzr/three-body-proofs/actions/runs/52565744485), then [the end of the proof, with its log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52589887637) |
| What must be trusted | Coq 8.18 and its usual axioms (real numbers, classical logic, choice, machine integers). For the sixteen long pieces only, also the compiler of the OCaml language, because they use `native_compute` |
| Reviewed by a specialist | no |
| New | the answer, as far as we know. The authors of the question wrote that nobody knew |

## Files

- [`coq/Enonce39.v`](coq/Enonce39.v): the statement. The file to read if you trust Coq, with `Statement15.v` and `Enonce.v` of [result XXXVII](../37-a-trio-that-never-separates/coq).
- [`coq/Miranda.v`](coq/Miranda.v): the theorem of Poincaré and Miranda in any dimension. [`coq/Proche.v`](coq/Proche.v): N laps solved at once.
- `coq/Retour.v`, `coq/Tours.v`: the laps next to an almost invariant torus. `coq/Tore5.v`, `coq/Ferme.v`: from the KAM theorem of result XXXVII to motions which stop after N laps. `coq/Kam5.v`, `coq/App5.v`: the area.
- `coq/Chemin5.v`, `coq/Fin39.v`: from the four numbers of each lap to a real motion which repeats itself. `coq/Total39.v`: the final theorem.

The other files are those of result XXXVII, which are used without any change.

- [`numerics/refrains.cpp`](numerics/refrains.cpp) computes the drawing of the web page: some of these starts, listed in [`numerics/starts.txt`](numerics/starts.txt). It is an ordinary computation, without error bounds. The proof does not use it.

```
bash coq/verify.sh -j 4      # about 24 hours of processor time. Needs Coq 8.18 with its native compiler: see native-coq.sh in result XXXVII
```
