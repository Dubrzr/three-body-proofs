[All the results](../../README.md) | **XLVII. A merry-go-round of equal stars always breaks** | [web page](https://dubrzr.github.io/three-body-proofs/results/47-equal-stars/)

# XLVII. A merry-go-round of equal stars always breaks

**Stars can turn together like the horses of a merry-go-round, without changing their distances. Can such a merry-go-round resist a small push? The rings of Saturn do it, because Saturn is very heavy. We prove that stars of equal masses never can, whatever their number and their figure: a small push grows exponentially, and the figure breaks. This was a conjecture of Moeckel, known only for 3, 4, and 24,306 stars or more.**

**Read the paper: [No relative equilibrium of equal masses is stable](paper/carousel.pdf)** (6 pages).

![Left: the inequality of one variable which settles all the cases from 10 stars on. Right: two numbers computed from each figure; a stable figure would be in the coloured region](paper/figure.png)

## Statement

A *relative equilibrium* is a motion of n bodies in the plane, under Newton's law, in which they turn around their centre of mass like the points of a rigid body. It is *spectrally stable* if all the eigenvalues of the linearized motion are imaginary, apart from eight trivial ones.

1. For every n ≥ 3, no relative equilibrium of n equal masses is spectrally stable. The same is true for masses close enough to equal ones.
2. If n bodies with arbitrary masses have a spectrally stable relative equilibrium, the largest mass is more than n^(1/3)/8 times the average mass.

## The question

In all the known stable examples one body is much heavier than the others. Rick Moeckel asked whether it is always so. This is problem 15 in the list of [Albouy, Cabral and Santos](https://arxiv.org/abs/1305.3191) (2012), who note that even the case of equal masses was proved only for 3, 4, and at least 24,306 bodies. Richard Montgomery states the case of masses close to equal ones, for every n, as a conjecture of Moeckel in chapter 1 of his book [Four open questions for the N-body problem](https://www.crm.cat/wp-content/uploads/2022/06/bookQ-copy.pdf). **This result proves it.** The full question of Moeckel, for arbitrary masses and more than four bodies, remains open.

## What was known

- n = 3: Euler and Lagrange. n = 4: Albouy (1996) found all the relative equilibria of four equal masses. [Hu and Wu](https://arxiv.org/abs/2612.05960) (December 2026) proved the full conjecture, for arbitrary masses, when n = 4.
- n ≥ 24,306: Roberts (1999), *Spectral instability of relative equilibria in the planar n-body problem*.
- n = 5, 6, 7: [Moczurad and Zgliczyński](https://arxiv.org/abs/1812.07279) (2019) proved by computer that there are exactly 5, 9 and 14 relative equilibria of equal masses, and [observed](https://arxiv.org/abs/2006.06768) numerically that they are unstable.

## How it works

1. **Two numbers.** If the figure is stable, the frequencies of its small oscillations are real numbers. So the sum of their squares and the sum of their fourth powers are not negative. These two sums are explicit functions of the distances and of the angles. Roberts used the first one.
2. **Ten stars or more.** The first sum is negative for every figure of ten points or more, in equilibrium or not. This follows from one inequality between functions of one variable, the two curves of the picture on the left, and from a classical tool, the functions of positive type. The proof takes half a page.
3. **Eight and nine stars.** The first sum can be positive, but then the second one is negative. The same tool works with triangles of stars instead of pairs. It remains to prove an inequality between the three sides of a triangle, which the computer does.
4. **Three to seven stars.** All the figures are known, 34 in total. We check each of them.

## Status

| | |
|---|---|
| Checked by Coq | n ≥ 8, completely, from the equation of the relative equilibria to the sign of the two sums: theorem `carousel` in [`coq/Main.v`](coq/Main.v). The inequalities are computed inside Coq. Also the inequality for all the figures of ten points or more: theorem `ten` in [`coq/Ten.v`](coq/Ten.v) |
| Rests on | no other result of this repository ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| With interval arithmetic | the same inequalities, with programs in C++ (5 seconds), and the 34 figures of 3 to 7 stars |
| On paper | the link between stability and the two sums (half a page, standard linear algebra), the case of masses close to equal ones, and point 2 of the statement |
| Taken from the literature | the complete lists for 4, 5, 6 and 7 equal masses, and a theorem of Shub for the masses close to equal ones |
| Altered versions | eleven, all rejected by Coq |
| What must be trusted | the written proof, the quoted theorems, and Coq 8.18 with its usual axioms (real numbers, floating-point arithmetic of the processor) |
| Reviewed by a specialist | no |
| New | as far as we know: the cases 8 ≤ n ≤ 24,305, a proof for n = 5, 6, 7, and point 2 |

## Files

- [`paper`](paper): the paper, its source and its figure.
- [`coq`](coq): `bash verify.sh` takes about a quarter of an hour, with Coq 8.18, Coquelicot and Interval. The order of the files is `Taylor` (interval arithmetic), `Tri` (the inequality on triangles), `Sums` and `Plane` (sums over points, pairs and triangles), `Waves`, `Pairs`, `Small` (the inequalities of one variable), `Ten`, `Nine`, `Close`, `Eight`, `Main`.
- [`numerics`](numerics): the C++ proofs, the certificates `nine.txt`, `eight.txt`, `close.txt`, the tests, the figure. `bash run.sh` takes about one minute.

## Where to look for a mistake

In Section 2 of the paper, which makes the link between stability and the two sums, and in the definitions at the beginning of `coq/Main.v` and `coq/Plane.v`. For n ≥ 8 everything else is checked by Coq.
