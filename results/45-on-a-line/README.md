[All the results](../../README.md) | **XLV. On a line, the trio breaks up** | [web page](https://dubrzr.github.io/three-body-proofs/results/45-on-a-line/)

# XLV. On a line, the trio breaks up

**Three bodies move on a line, attract each other, and bounce when they touch. Will they stay together? We suppose that each body is at least ten times lighter than the previous one. Then, for almost every start, one of the two outer bodies ends up leaving for ever. Trios which stay together exist, but the chance of finding one at random is zero.**

**Read the paper: [Three bodies on a line: almost every motion ends with an escape](paper/line.pdf)** (8 pages).

**Read the paper:** [Three bodies on a line: almost every motion ends with an escape](paper/line.pdf) (8 pages).

![Left: masses 100, 10, 1, every start ends with an escape. Right: three equal masses, the orange starts never separate](paper/figure.png)

## Statement

Three bodies on a line, in this order, with masses m1 ≥ 10 m2 and m2 ≥ 10 m3 > 0. They follow Newton's law and bounce elastically when two neighbours meet.

1. For almost every start with negative energy, one of the two outer bodies leaves for ever, in the future and in the past. So the bounded motions and the oscillatory motions have measure zero.
2. Every motion which never ends is unstable: at each meeting of the two lighter bodies, the gap between two neighbouring motions is stretched by a factor which stays above a number larger than 1. In particular all the periodic motions are hyperbolic.

## The question

An oscillatory motion goes farther and farther away, without any limit, and yet always comes back. Alekseev conjectured in 1970 that such motions have measure zero in the three-body problem. This has been called [the central problem in qualitative analysis of the three-body problem](https://arxiv.org/abs/1805.00800), and [it is still open](https://arxiv.org/abs/2610.25750). **This result settles it on a line, for the masses above. It says nothing about three bodies in the plane or in space**, where the motions on a line are exceptional.

It is not true for all masses that bounded motions are exceptional: for three equal masses, the computations of Mikkola and Hietarinta show stable motions around the periodic motion of Schubart (in orange on the right of the picture).

## What was known

- Oscillatory motions exist on a line: Llibre and Simó (1980), Saari and Xia (1989), Kaplan (1999).
- Wojtkowski (1990) found the mechanism which makes every motion unstable, for balls which fall on each other and do not attract each other, when their masses decrease upwards.
- A [short review by Marchal](https://doi.org/10.1017/S1743921314007790) (2014) says that the oscillatory motions have measure zero, without a proof or a reference.
- We have found no proof in any case of the three-body problem which is not integrable. See also [XLIV](../44-boomerang-stars), which proves a weaker statement in three other versions of the problem.

## How it works

1. **The order is reversed.** Take a start, and a second one where the light body begins a little farther and a little faster. It meets the middle body a little later, when this one has slowed down. So it receives a smaller kick, and comes out nearer and slower.
2. **The gap grows.** At every meeting the gap between the two motions is reversed in this way, and stretched. Between two meetings it never shrinks.
3. **No room.** A trio which stays together always meets again in a small bounded region. If such trios had a chance to happen, there would be whole curves of them. These curves would be stretched at every meeting, for ever, in a region where they have no room.

Step 1 could fail because of the attraction between the two light bodies, and near the collisions of the three bodies together. The computer proves that it fails only when the light body is about to leave.

## Status

| | |
|---|---|
| With interval arithmetic | three facts about one flight of the light body, for all the starts and all the masses at once: 1,955 tasks, 16,101,538 boxes, 91 hours of computation, with the library CAPD |
| Checked by Coq | the algebra: the inequality on the attractions, the two criteria of escape, the signs at a meeting, the stretching, the bound of the length, [`coq/Line.v`](coq/Line.v) |
| Rests on | no other result of this repository ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| On paper | the rest, in particular the step "if they had a chance to happen, there would be whole curves of them", which uses the theory of Katok and Strelcyn |
| Tests, not used in the proof | a second program, in ordinary precision and with other variables, agrees with the first one on 1,363 flights and passages taken at random; on 347,363 other random states, its values lie inside the bounds found by the first one; it also tried the three facts on 2 million random starts, without any exception |
| Altered versions | nine, all rejected by Coq |
| What must be trusted | the written proof, the quoted theorems, our C++ programs and CAPD, and Coq 8.18 with its usual axioms |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`paper`](paper): the paper, its source and its figure.
- [`coq`](coq): `bash verify.sh` takes a few seconds, with Coq 8.18.
- [`numerics`](numerics): the programs of the three facts, the list of the tasks, their outputs, and the check that the boxes cover everything.

## Where to look for a mistake

First in the three facts (A), (B), (C) of Section 3 of the paper: everything else is deduced from them, and they depend on our programs. Then in "Long trips", in Section 5, where we check the hypotheses of the theorem of Katok and Strelcyn.
