[All the results](../../README.md) | **XLIV. Boomerang stars** | [web page](https://dubrzr.github.io/three-body-proofs/results/44-boomerang-stars/)

# XLIV. Boomerang stars

**A boomerang star goes farther and farther away, without any limit, and yet it always comes back. Such motions exist. Can one of them happen by luck? We prove that no patch of starting points, however small, is made of boomerangs: as close as you like to each of them, another start sends the star away for ever.**

**Read the paper: [Oscillatory motions fill no open set](paper/oscillatory.pdf)** (7 pages).

**Read the paper:** [Oscillatory motions fill no open set](paper/oscillatory.pdf) (7 pages).

![Left: the starts of Sitnikov's problem. Right: the two families of windows](paper/figure.png)

## Statement

In three classical versions of the three-body problem, the oscillatory motions form a nowhere dense set, and each of them is a limit of motions which escape:

1. Sitnikov's problem, for every eccentricity between 0 and 1;
2. the planar circular restricted problem, for every mass ratio and every large Jacobi constant;
3. the isosceles problem with three positive masses and a rotation, outside of a closed set of measure zero of masses and eccentricities (three equal masses with eccentricity 1/2 are not in it).

In Sitnikov's problem, moreover, almost every motion which never escapes is either inside an island of motions which never escape, and then it is bounded, or it has zero Lyapunov exponents. So almost every oscillatory motion has zero Lyapunov exponents.

## The question

Alekseev conjectured in 1970 that oscillatory motions have measure zero: a start taken at random has no chance to give one. According to [Gorodetski and Kaloshin](https://arxiv.org/abs/2610.25750), the conjecture probably goes back to Kolmogorov, and Arnold called it the central problem of celestial mechanics. It is still open, also for the three problems above. **This result does not prove it.** It proves the same statement with "patch" in the place of "positive measure", and says what a counterexample would look like.

## What was known

- Oscillatory motions exist: Sitnikov (1960), then Alekseev, Moser, and many others.
- They are numerous in the sense of dimension: Gorodetski and Kaloshin proved that the dimension of their set is often as large as possible.
- We have found neither of the two statements above in the literature. The idea that the small area near a fixed point forbids some patches is due to Mather (1981), for maps of a compact surface.

## How it works

1. **Two windows.** When the star crosses the plane of the pair, the pair is opening or closing. At some moments of its cycle a fast star is thrown away for ever. So a star which comes back from a long trip and leaves for another one can only leave at certain moments, and come back at certain moments.
2. **Same windows, same length.** Take a patch of starts which never escape. All of them must use the same window to leave and the same window to come back. So their long trips last the same time, up to two turns of the pair.
3. **No room.** Gravity keeps the area of the patch. But all the trips which last longer than a given time fill a very small area, which tends to zero when this time grows. The patch does not fit in. So its trips cannot become longer and longer.

## Status

| | |
|---|---|
| Checked by Coq | in part: the windows, the argument of the patch, and the fact that of two stars launched together the faster stays ahead, [`coq/Oscillatory.v`](coq/Oscillatory.v). The conservation of the area and the continuity of the motions are hypotheses there |
| Rests on | no other result of this repository ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| With interval arithmetic | the small lemma on the windows, for all eccentricities at once, by two independent programs; two motions of three equal masses |
| On paper | the rest, in particular the theorem on the Lyapunov exponents, which uses the theory of Katok and Strelcyn |
| Tests, not used in the proof | 464 paths of starts for Sitnikov's problem, 1,464 for the planar restricted problem and 24 for three equal masses: the length of a long trip never changes by more than one turn of the pair before the path meets an escape |
| Altered versions | eight, all rejected by Coq |
| What must be trusted | the written proof, the quoted theorems, the C++ programs, and Coq 8.18 with its usual axioms |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`paper`](paper): the paper, its source and its figure.
- [`coq`](coq): `bash verify.sh` takes a few seconds, with Coq 8.18.
- [`numerics`](numerics): `lemma2.cpp` and `lemma2_capd.cpp` check the lemma on the windows, `equal_masses_capd.cpp` the statement on three equal masses; `tests` contains the tests and the programs of the figure.

## Where to look for a mistake

First in Section 2 of the paper, "Long trips have the same length": everything else rests on this half page. Then in Section 3, for the other two problems, and in the two steps in italics of Section 4.
