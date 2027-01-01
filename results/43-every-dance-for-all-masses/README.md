[All the results](../../README.md) | **XLIII. Every dance, whatever the weights** | [web page](https://dubrzr.github.io/three-body-proofs/results/43-every-dance-for-all-masses/)

# XLIII. Every dance, whatever the weights

**Take three stars. Choose their masses, as you like. Choose a dance, that is any order in which they line up again and again (two equal alignments in a row cancel). There is a motion, under gravity alone, which makes this dance without a collision, and which then starts again.**

**Read the papers:**
[Part I, with a small rotation](paper/all-masses-1.pdf) (8 pages, no computer in the proof) and
[Part II, without any rotation](paper/all-masses-2.pdf) (9 pages, with a computer).

## Statement

Let m₁, m₂, m₃ > 0 be any masses and let h < 0. There is J₀ > 0 such that, for every angular momentum J with |J| < J₀, zero included, every free homotopy class of the planar three-body problem contains a solution with energy h and angular momentum J, without collision and periodic up to a rotation.

In other words: each time the three bodies are on a line, write the number of the body in the middle, and erase two equal neighbours. Every cyclic word which can remain at the end is the word of some motion, for all masses. The detours which are erased are part of the motion; the theorem does not say that they can be avoided.

## The question

Wu-Yi Hsiang asked if every free homotopy class contains a solution. See the paper of Richard Moeckel and Richard Montgomery, [Realizing all reduced syzygy sequences in the planar three-body problem](https://arxiv.org/abs/1412.2263) (2015).

## What was known

- Masses equal or close to equal, and J small but not zero: Moeckel and Montgomery (2015). For a large open set of masses, [Moeckel](https://doi.org/10.1134/S1560354707050012) (2007) had built motions which visit the same shapes in any order.
- J = 0 and equal masses: [result X](../10-every-family) of this project. Masses close to 1, 1, 1/2: [result XXXVI](../36-every-dance-with-different-masses).
- All the other masses: we have found no answer.

**A neighbour.** On 31 December 2026, OpenAI released [a preprint](https://github.com/openai/math/blob/main/preprints/Symplectic-approximation-and-scattering-in-the-Newtonian-three-body-problem-December-29-2026/paper.pdf), also written by an AI, on three bodies of any masses with a small rotation. Its main theorem is checked by the proof assistant Lean, according to its authors. The two works were done independently. Theirs says much more about the dynamics, and nothing about homotopy classes. One step is common: the turn of part I is transverse for all masses. Its main ingredient was already in a paper of [Hu, Long and Sun](https://doi.org/10.1007/s00205-014-0749-6) (2014, Section 5).

## How it works

1. **The letters.** The three stars come out of a near triple collision with the shape of an equilateral triangle, and take for a while the shape of an alignment. They oscillate around it, and fall back to an equilateral triangle. This writes one letter of the dance, the number of the star in the middle. One alignment is enough for the three letters, and this is what makes the proof work for all masses.
2. **From one letter to the next, with a small rotation.** Near the triple collision the triangle turns by 360 degrees without changing its shape, and comes out again. This is part I. No computer is needed.
3. **From one letter to the next, without rotation.** The triangle cannot turn. It takes another way: it becomes an alignment, comes out of the near collision with this shape, falls back with the same shape, and does everything again backwards. The second half of the film is the first half seen in reverse, so it erases what the first half has written. This is part II.
4. **One orbit for each choice of masses.** The way of part II needs one very special orbit, from the equilateral triangle to an alignment. When two stars are light, this orbit is caught between two walls, which we give by simple formulas. For the other masses a computer finds it, with interval arithmetic, in 77,537 rectangles which cover all the masses.

## Status

| | |
|---|---|
| Checked by Coq | in part: the algebra of the two papers, [`coq/AllMasses.v`](coq/AllMasses.v) (31 statements) and [`coq/AllMassesJ0.v`](coq/AllMassesJ0.v) (26 statements). Coq does not check the reasoning on the orbits, nor the long computations |
| Rests on | no other result of this repository ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Part I | a proof on paper, without computer. It uses two facts published by Moeckel |
| Part II | a proof on paper, and C++ programs in which every rounding error is bounded ([`numerics`](numerics)) |
| The long computation | 77,537 rectangles of masses, certified by one single program on GitHub's machines, in four runs: [1](https://github.com/Dubrzr/three-body-proofs/actions/runs/53094313744), [2](https://github.com/Dubrzr/three-body-proofs/actions/runs/53127707501), [3](https://github.com/Dubrzr/three-body-proofs/actions/runs/53130012813), [4](https://github.com/Dubrzr/three-body-proofs/actions/runs/53136563688). Another program checks with exact fractions that they cover everything |
| Second opinion | another program, with other coordinates and the library CAPD, found the orbit again for 254 pairs of masses out of 512 taken at random. It is not precise enough to conclude for the others |
| Tests, not used in the proof | a dance without rotation for the masses 1, 0.6 and 0.35, built as in part II and closed with more than 20 digits ([`numerics/tests/closed_dance.cpp`](numerics/tests/closed_dance.cpp)); the printed formulas at millions of random points |
| Altered versions | twelve, all rejected by Coq ([`coq/TAMPERING.md`](coq/TAMPERING.md)) |
| What must be trusted | the written proofs, the C++ programs, and Coq 8.18 with its usual axioms (real numbers, classical logic, functional extensionality) |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`paper`](paper): the two papers and their sources.
- [`coq`](coq): the algebra. `bash verify.sh` takes less than a minute, with Coq 8.18 and Coquelicot.
- [`numerics`](numerics): the programs of part II, the certified rectangles, the program which checks that they cover all the masses, and the tests.

## Where to look for a mistake

Part I: Proposition 5. Part II: Section 2, then the definition of a good start with Lemmas 6 and 9, then the program `heavy.cpp`.
