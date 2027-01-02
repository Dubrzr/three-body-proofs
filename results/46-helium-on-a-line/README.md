[All the results](../../README.md) | **XLVI. Helium plays heads or tails** | [web page](https://dubrzr.github.io/three-body-proofs/results/46-helium-on-a-line/)

# XLVI. Helium plays heads or tails

**An atom of helium is a nucleus with two electrons: three bodies. Put them on a line, one electron on each side; each electron falls on the nucleus, bounces, goes away, and falls again. Write in advance any order for the hits, left, left, right, left, right... for ever, in the past and in the future. We prove that the atom has one motion, and only one, which follows this order. All these motions are unstable, and if the start is taken at random the atom ends up losing an electron.**

**Read the paper: [Classical helium on a line: one bound motion for each sequence of collisions](paper/helium.pdf)** (9 pages).

![Each point is a start. Left: number of hits before an electron leaves. Right: the starts which keep both electrons, in the future and in the past](paper/figure.png)

## Statement

Two electrons on a line, on the two sides of a fixed nucleus of charge Z ≥ 2 (helium: Z = 2; the ions Li⁺, Be²⁺, ...: Z = 3, 4, ...; Z can be any real number ≥ 2). They are attracted by the nucleus, repel each other, and bounce on the nucleus. The total energy is negative. A motion is *bound* if no electron ever leaves, neither in the future nor in the past.

1. For every sequence of 1 and 2, without end on both sides, in which both numbers appear infinitely many times on each side, there is exactly one bound motion, up to the choice of the origin of time, in which the electrons hit the nucleus in this order. There are no other bound motions.
2. All these motions are unstable, at a uniform rate. In particular all the periodic motions are hyperbolic.
3. For almost every start one electron leaves in the future, and one came from infinity in the past.

## The question

In 1991 [Ezra, Richter, Tanner and Wintgen](https://epub.uni-regensburg.de/1418/1/richter70.pdf) computed energy levels of the true helium atom from the motions of this small classical system. Their computations showed that it is completely chaotic. The textbook [Chaos: Classical and Quantum](https://www.chaosbook.org/chapters/helium.pdf), at the end of its chapter on helium, says that the numerical evidence has no exception, but that a proof of three facts is still missing: the periodic motions are all unstable, the sequences label them without repetition, and every sequence occurs. **This result proves the three facts**, for helium and for all the ions of the same family.

It does not cover the ion H⁻ (Z = 1), a nucleus which moves, or electrons which leave the line.

## What was known

- The facts above, numerically, since 1991: see also Richter, Tanner and Wintgen (1993), and the review of Tanner, Richter and Rost (2000).
- [Bai, Gu and Yuan](https://doi.org/10.1016/S0167-2789(98)00006-2) (1998) studied the sequences by geometric methods. Their abstract announces a proof that every sequence occurs, and a link with the baker's map, where each sequence occurs once. Later texts speak of numerical evidence. We could not read the full article.
- [Sano](https://arxiv.org/abs/nlin/0305032) (2003) studied a nucleus which moves, numerically, and asked for a rigorous proof.
- For points 2 and 3 of the statement we have found no proof.

## How it works

1. **Delay and energy.** Compare two motions. In the second one the left electron is a little late. Because of the repulsion the two electrons exchange a little more or a little less energy. If the late electron receives energy, it goes farther, comes back later, and the delay grows.
2. **The right correction.** At a given time the exchange may have the wrong sign. We found a formula for a correction which makes the sign always right. So one number, made with the delay and the energy, can only increase. This is the heart of the proof. It comes down to one inequality between four numbers.
3. **Order.** Put the starts on a map (the picture). Along a curve which goes up, the late electron is later and later, so the possible futures appear in order: first the starts where one electron leaves, then those where the other electron hits next, then those where the same one hits again, then those where the other electron leaves. So each future is one curve which goes down, each past is one curve which goes up, and a future and a past meet exactly once.

## Status

| | |
|---|---|
| Checked by Coq | the heart of the proof, completely: from the equations of motion to the increase of the quantity, for all Z ≥ 2, theorem `growth` in [`coq/Motion.v`](coq/Motion.v); the inequality is computed inside Coq (12,825 boxes, 20 seconds) |
| Rests on | no other result of this repository ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| With interval arithmetic | the same inequality, with a second program in C++: 1 second |
| On paper | the rest: the hits, the neighbourhood of the triple collisions, the order on the curves, and the last step, which uses the theory of Katok and Strelcyn (only for point 3) |
| Tests, not used in the proof | a program written separately tried the lemmas on 90,860 pairs of hits and 12,000 other starts, without any exception; it finds the periodic motion of each short sequence, and its instability agrees with the table of the textbook, with four decimals, for the seven shortest ones |
| Altered versions | ten, all rejected by Coq |
| What must be trusted | the written proof, the quoted theorems, and Coq 8.18 with its usual axioms (real numbers, floating-point arithmetic of the processor) |
| Reviewed by a specialist | no |
| New | points 2 and 3, as far as we know; for point 1 see Bai, Gu and Yuan above |

## Files

- [`paper`](paper): the paper, its source and its figure.
- [`coq`](coq): `bash verify.sh` takes about three minutes, with Coq 8.18, Coquelicot and Interval. The order of the files is `Slopes` (interval arithmetic with slopes), `Ineq` (the formula), `Comp` (the computation), `Growth` (the algebra), `Motion` (the theorem), `Hits` (small computations of the paper).
- [`numerics`](numerics): the C++ proof of the inequality, the tests, the periodic motions, the figure. `bash run.sh` takes about one minute.

## Where to look for a mistake

Not in the inequality. Rather in Sections 5 and 6 of the paper: what happens near a collision of the two electrons and the nucleus at the same time, and the order of the futures along a curve. Everything else is deduced from them.
