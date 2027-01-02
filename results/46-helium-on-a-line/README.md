[All the results](../../README.md) | **XLVI. Helium plays heads or tails** | [web page](https://dubrzr.github.io/three-body-proofs/results/46-helium-on-a-line/)

# XLVI. Helium plays heads or tails

**An atom of helium is a nucleus with two electrons: three bodies. Put them on a line, one electron on each side; each electron falls on the nucleus, bounces, goes away, and falls again. Write in advance any order for the hits, left, left, right, left, right... for ever, in the past and in the future. We prove that the atom has one motion, and only one, which follows this order. All these motions are unstable, and if the start is taken at random the atom ends up losing an electron.**

**Read the paper: [Classical helium on a line: one bound motion for each sequence of collisions](paper/helium.pdf)** (8 pages).

![Each point is a start. Left: number of hits before an electron leaves. Right: the starts which keep both electrons, in the future and in the past](paper/figure.png)

## Statement

Two electrons on a line, on the two sides of a fixed nucleus of charge Z ≥ 2 (helium: Z = 2; the ions Li⁺, Be²⁺, ...: Z = 3, 4, ...; Z can be any real number ≥ 2). They are attracted by the nucleus, repel each other, and bounce on the nucleus. The total energy is negative. A motion is *bound* if no electron ever leaves, neither in the future nor in the past.

1. For every sequence of 1 and 2, without end on both sides, in which both numbers appear infinitely many times on each side, there is exactly one bound motion, up to the choice of the origin of time, in which the electrons hit the nucleus in this order. There are no other bound motions.
2. All these motions are unstable, at an explicit rate: a small change of the start grows, in a suitable sense, by a factor of at least 1 + 1/(10 Z) each time the hits change of electron. In particular all the periodic motions are hyperbolic.
3. For almost every start one electron leaves in the future, and one came from infinity in the past.

## The question

In 1991 [Ezra, Richter, Tanner and Wintgen](https://epub.uni-regensburg.de/1418/1/richter70.pdf) computed energy levels of the true helium atom from the motions of this small classical system. Their computations showed that it is completely chaotic. The textbook [Chaos: Classical and Quantum](https://www.chaosbook.org/chapters/helium.pdf), at the end of its chapter on helium, says that the numerical evidence has no exception, but that a proof of three facts is still missing: the periodic motions are all unstable, the sequences label them without repetition, and every sequence occurs. **This result proves the three facts**, for helium and for all the ions of the same family, and Coq has checked this proof.

It does not cover the ion H⁻ (Z = 1), a nucleus which moves, or electrons which leave the line.

## What was known

- The facts above, numerically, since 1991: see also Richter, Tanner and Wintgen (1993), and the review of Tanner, Richter and Rost (2000).
- [Bai, Gu and Yuan](https://doi.org/10.1016/S0167-2789(98)00006-2) (1998) studied the sequences by geometric methods. Their abstract announces a proof that every sequence occurs, and a link with the baker's map, where each sequence occurs once. Later texts speak of numerical evidence. We could not read the full article.
- [Sano](https://arxiv.org/abs/nlin/0305032) (2003) studied a nucleus which moves, numerically, and asked for a rigorous proof.
- For points 2 and 3 of the statement we have found no proof.

## How it works

1. **Delay and energy.** Compare two motions. In the second one the left electron is a little late. Because of the repulsion the two electrons exchange a little more or a little less energy. If the late electron receives energy, it goes farther, comes back later, and the delay grows.
2. **The right correction.** At a given time the exchange may have the wrong sign. We found a formula for a correction which makes the sign always right. So one number, made with the delay and the energy, can only increase. It comes down to one inequality between four numbers.
3. **Two barriers.** An electron which goes away with enough energy never comes back. An electron which leaves the nucleus while the other one falls, with enough energy, never comes back either. Each time we give a limit, with a formula, and a quantity which can only increase beyond it.
4. **Order.** Put the starts on a map (the picture). Along a curve which goes up, from one barrier to the other, the possible futures appear in order: the other electron hits next, then the same one hits again. Each of the two parts is sent by the motion to a curve which goes again from one barrier to the other. So we can choose the next hit, then the following one, and so on: every sequence occurs. And if two starts had the same sequence, the distance between them would grow for ever, by step 2: so there is only one.

## Status

| | |
|---|---|
| Checked by Coq | points 1 and 2, completely, from Newton's equations on, for all Z ≥ 2 and all negative energies: theorems `main` and `main2`, in [`coq/Final.v`](coq/Final.v) and [`coq/Final2.v`](coq/Final2.v). What is proved is written in one short file, [`coq/Statement.v`](coq/Statement.v) |
| Rests on | no other result of this repository ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| On paper | point 3. It uses a general theorem of Katok and Strelcyn (1986), which has not been formalized, as far as we know |
| With interval arithmetic | the main inequality once more, with a second program in C++: 1 second |
| Tests, not used in the proof | a program written separately tried the lemmas on 90,860 pairs of hits and 5,020 other starts, without any exception; it finds the periodic motion of each short sequence, and its instability agrees with the table of the textbook, with four decimals, for the seven shortest ones |
| Altered versions | eighteen, all rejected by Coq |
| What must be trusted | for points 1 and 2: the file `Statement.v`, and Coq 8.18 with its usual axioms (real numbers, classical logic, floating-point arithmetic of the processor); for point 3: the written proof too, and the quoted theorems |
| Reviewed by a specialist | no |
| New | points 2 and 3, as far as we know; for point 1 see Bai, Gu and Yuan above |

## Files

- [`paper`](paper): the paper, its source and its figure.
- [`coq`](coq): the proof, 44 files. `bash verify.sh` compiles everything (three minutes with two processors), prints the theorems and the axioms, then tries the altered versions (ten minutes). Needed: Coq 8.18, Coquelicot and Interval.
- [`numerics`](numerics): the C++ proof of the inequality, the tests, the periodic motions, the figure. `bash run.sh` takes about one minute.

| Coq files | |
|---|---|
| `Statement` | the definitions and the two theorems |
| `Ode`, `Diff`, `Stop` | polynomial differential equations: existence, uniqueness, dependence on the start, derivative |
| `Field`, `Arc`, `Alt`, `Five`, `Run` | the equations in variables which are regular at the hits; the five things which can happen after a hit |
| `Slopes`, `Ineq`, `Comp`, `Growth`, `Motion`, `Alg`, `Var`, `Grow` | the quantity which increases |
| `Ineq2`, `Bar`, `Bar2`, `Rev` | the two barriers, the reversal of time |
| `Open`, `Deriv`, `Curve`, `Order`, `Strip`, `Exist`, `Limit`, `Uniq` | the map from hit to hit, the order on the curves, existence and uniqueness |
| `Phys`, `Flight`, `Atom`, `One`, `Clock`, `Regular`, `Build`, `Scale`, `Bound`, `Final` | back to Newton's equations: theorem 1 |
| `Omega`, `Matrix`, `Chain`, `Flights`, `Final2` | the derivative is a matrix of determinant 1, growth, periodic motions: theorem 2 |

## Where to look for a mistake

For points 1 and 2, only in the file `coq/Statement.v`: does it say what it should say? For point 3, in Section 8 of the paper.
