[All the results](../../README.md) | **XLVII. A merry-go-round of equal stars always breaks** | [web page](https://dubrzr.github.io/three-body-proofs/results/47-equal-stars/)

# XLVII. A merry-go-round of equal stars always breaks

**Stars can turn together like the horses of a merry-go-round, without changing their distances. Can such a merry-go-round resist a small push? The rings of Saturn do it, because Saturn is very heavy. We prove that stars of equal masses never can, whatever their number and their figure: a small push grows exponentially, and the figure breaks. This was a conjecture of Moeckel, known only for 3, 4, and 24,306 stars or more.**

**Read the paper: [No relative equilibrium of equal masses is stable](paper/carousel.pdf)** (6 pages).

![Left: the inequality of one variable which settles all the cases from 10 stars on. Right: two numbers computed from each figure; a stable figure would be in the coloured region](paper/figure.png)

## Statement

A *relative equilibrium* is a motion of n bodies in the plane, under Newton's law, in which they turn around their centre of mass like the points of a rigid body. It is *spectrally stable* if all the eigenvalues of the linearized motion are imaginary, apart from eight trivial ones.

1. For every n ≥ 3, no relative equilibrium of n equal masses is spectrally stable. The same is true for masses close enough to equal ones.
2. If n bodies with arbitrary masses have a spectrally stable relative equilibrium, the largest mass is more than n^(1/3)/6 times the average mass.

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
4. **Three to seven stars.** All the figures are known, 34 in total, and one can check each of them: this is what the paper does. Coq does not use this list. It makes a complete search: it cuts the set of all the figures into small boxes, and shows that no box contains a figure which could be stable. This needs 1,539 steps for four stars, 43,659 for five, 1.5 million for six and 51 million for seven.
5. **Any masses.** The first sum is also negative when no star is much heavier than the others. The proof looks at the figure at one well chosen scale, and takes half a page.

## Status

| | |
|---|---|
| Checked by Coq | completely, for n = 3, 4, 5, 6 and for all n ≥ 8, from Newton's law to a small deviation which grows exponentially: point 1, for equal masses and for masses close to equal ones, and point 2, for any masses. The theorems are `equal_carousel`, `almost_equal_carousel` and `a_heavy_star_is_needed`, in [`coq/Statement47.v`](coq/Statement47.v). All the computations are done inside Coq |
| Rests on | no other result of this repository ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Being checked by Coq | 7 equal masses. The search is the same as for 6, and needs several hundred hours of computing. It has been running on GitHub's machines since 2 January 2027 |
| With interval arithmetic | the inequalities for n ≥ 8 once more, with programs in C++ (5 seconds), and the 34 figures of 3 to 7 stars |
| Taken from the literature | the complete list for 7 equal masses, until the search is finished |
| Altered versions | thirty-one, all rejected by Coq |
| What must be trusted | Coq 8.18 with its usual axioms (real numbers, choice, floating-point arithmetic of the processor), and the definitions of `coq/Words.v`. For 7 stars, the quoted theorem and our program |
| Reviewed by a specialist | no |
| New | as far as we know: the cases 8 ≤ n ≤ 24,305, a proof for n = 5, 6, 7, and point 2 |

## Files

- [`paper`](paper): the paper, its source and its figure.
- [`coq`](coq): the definitions are in `Words`, the three theorems in `Statement47`. `bash compile.sh DIR` checks everything but the search for six and seven stars, in a quarter of an hour, with Coq 8.18, Coquelicot, Interval and Mathematical Components. `bash verify.sh` does everything, but the search for seven stars needs several hundred hours of one processor: on GitHub it is shared between many computers. The order of the files:
  - eight stars or more: `Taylor` (interval arithmetic), `Tri` (the inequality on triangles), `Sums` and `Plane` (sums over points, pairs and triangles), `Waves`, `Pairs`, `Small` (the inequalities of one variable), `Ten`, `Nine`, `Close`, `Eight`, `Main`;
  - four to seven stars: `Lp` and `Heur` (how to choose the multipliers; nothing to prove there), `Cell` and `Low` (Taylor's formula for a pair of stars), `Prog` (the search), `Sound` (the search cannot be wrong), `Sym` (why it is enough to look at one numbering of the stars), `Cover` (the search cut in parts), `Four`, `Five`, and the folder `search` for six and seven;
  - from the two sums to a deviation which grows: `Spectrum`, `Modes` (eigenvalues and traces), `Blocks`, `Glue`, `Reel`, `Newton`;
  - `Near` (masses close to equal ones), `Heavy` (any masses), `Three` (three stars).
- [`numerics`](numerics): the C++ proofs, the certificates `nine.txt`, `eight.txt`, `close.txt`, the tests, the figure. `bash run.sh` takes about one minute. `search.cpp` is a fast copy of the search, used only to cut the work into parts.

## Where to look for a mistake

In the definitions of `coq/Words.v`, about thirty lines: Newton's law, its linearization, a figure which turns as one block. Everything else is checked by Coq, except for 7 stars: see Section 5 of the paper and `numerics/small.cpp`.
