[All the results](../../README.md) | **XV. A dance that holds** | [web page](https://dubrzr.github.io/three-body-proofs/results/15-seven-questions/)

# XV. A dance that holds

**Three bodies are released without velocity. They fly around each other, stop all together, go back, and start again for ever. And this motion is stable: to first order, no small disturbance grows exponentially.**

**Read the paper: [Answers to seven questions on brake orbits](paper/seven-questions.pdf)** (7 pages). It covers this result and the results [IX](../09-dropped-at-rest), [XVI](../16-next-to-a-triple-collision), [XXXVII](../37-a-trio-that-never-separates), [XXXVIII](../38-first-in-first-out) and [XXXIX](../39-a-corner-full-of-refrains). The program [`paper/check.py`](paper/check.py) recomputes the orbit in one minute.

## Statement

For the masses 8, 12 and 15 there is a motion of the three bodies in the plane, under Newton's law, without collision, which

1. starts at rest, from a triangle which is not flat, and is periodic (the period is 1.343778256519, for G = 1 and a distance 1 between the bodies 8 and 12 at the start);
2. is linearly stable: all its multipliers lie on the unit circle. Their real part is 1, or one of two numbers, the first between −0.7327 and −0.7326, the second between 0.4010 and 0.4011.

A *multiplier* is a complex number λ such that the linearized equation along the motion has a non-zero solution which is multiplied by λ after each period. If one of them had a modulus greater than 1, some small disturbances would grow exponentially.

## The question

On 18 December 2026, Hristov, Hristova, Montgomery and Trettel asked seven questions about *brake orbits*, the motions which start at rest (*Surveying three-body brake orbits*, [arXiv:2612.31057](https://arxiv.org/abs/2612.31057)). The second one is: "Is every periodic brake orbit linearly unstable?" The answer is no.

| | Question | They expected | Here |
|---|---|---|---|
| 1 | Are there infinitely many periodic brake orbits without collision, for equal masses? | Probably yes | **Yes** ([IX](../09-dropped-at-rest), [XII](../12-from-rest-to-rest)) |
| 2 | Is every periodic brake orbit linearly unstable? | No, for some unequal masses | **No** (this result) |
| 3 | Are there brake orbits that stay bounded and never repeat? | Yes | **Yes**, for equal masses ([IX](../09-dropped-at-rest)) |
| 4 | Do almost all the starts from rest end with an escape? | No, for some unequal masses. Probably yes for equal masses | **No**, for the masses 8, 12, 15 ([XXXVII](../37-a-trio-that-never-separates)) |
| 5 | Do the starts of the periodic brake orbits, with all their limits, have a positive measure? | The pictures suggest yes | **Yes**, for the masses 8, 12, 15 ([XXXIX](../39-a-corner-full-of-refrains)). Open for equal masses |
| 6 | Does every set of starts which share their first k alignments give birth to at least two new sets at the next alignment? | Probably | **No**, for equal masses ([XXXVIII](../38-first-in-first-out)) |
| 7 | Do the maps "start → k-th alignment" extend continuously to the starts which end in a triple collision? | The pictures suggest yes | **Yes**, for equal masses ([XVI](../16-next-to-a-triple-collision)) |

## What was known

- Stable periodic brake orbits had been found by simulation: in the article above, for other masses (2:3:4 among them), and by G. Maissouradze (2026). The authors of the question expected the answer no.
- What is new, as far as we know, is a proof.

## How it works

1. **Finding it.** The motion was found by an ordinary search among many masses. Its first half, from one rest to the next one, is cut into 496 steps.
2. **Whole numbers with an error bar.** Coq computes the motion with integers, and each of them carries a bound of its error. The neighbouring motions are followed too, in a frame which turns and stretches with them; otherwise the errors would swallow everything, because the bodies pass very close to each other (1.5 ten-thousandths of the starting distance).
3. **From almost to exactly.** The computed motion almost stops. Near its start there is an exact start from which the bodies stop exactly: this is a fixed point of a contraction. A motion which stops goes back the way it came, so it is periodic.
4. **Stability.** Four things are set apart because they are the same for all motions: turning the picture, shifting the time, the energy, the angular momentum. A system of four equations is left. Its solutions depend on the signs of a few polynomials, and Coq computes them.

## Status

| | |
|---|---|
| Checked by Coq | yes: `question_2` in [`coq/Question2.v`](coq/Question2.v). Eight [altered inputs](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [III](../03-a-refuted-conjecture): whole numbers which carry an error bar ([the whole picture](../../README.md#how-the-proofs-rest-on-one-another)) |
| Reviewed by a specialist | no |
| New | the proof, as far as we know |

## Files

- [`coq/Statement15.v`](coq/Statement15.v): the definitions (Newton's law, rest, the linearized equation, multipliers). It fits on one page.
- [`coq/Question2.v`](coq/Question2.v): the theorem. [`coq/Controle2.v`](coq/Controle2.v) checks that the statement is not empty.
- `coq/V2_1.v` to `coq/V2_8.v`: the computation, in eight pieces. The other files are the rest of the proof.

```
bash coq/verify.sh -j 2     # about ten minutes with two cores
```

## Limits

- For equal masses the question remains open. We know of no stable periodic brake orbit in this case.
- Linear stability is not stability for ever. It says that a small disturbance does not grow exponentially.
- The theorem is about disturbances in the plane.
