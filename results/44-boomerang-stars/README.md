[All the results](../../README.md) | **XLIV. Boomerang stars** | [web page](https://dubrzr.github.io/three-body-proofs/results/44-boomerang-stars/)

# XLIV. Boomerang stars

**A boomerang star goes farther and farther away, without any limit, and yet it always comes back. Such motions exist. Can one of them happen by luck? We prove that no patch of starting points, however small, is made of boomerangs: as close as you like to each of them, another start sends the star away for ever.**

**Read the paper: [Oscillatory motions fill no open set](paper/oscillatory.pdf)** (7 pages).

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

For Sitnikov's problem the whole proof is elementary: no theorem more recent than Baire's (1899) is needed, and no computer.

## Status

| | |
|---|---|
| Checked by Coq | point 1, Sitnikov's problem, completely, from Newton's law on and for all eccentricities between 0 and 1: [`coq/Statement.v`](coq/Statement.v) contains the statement, and can be read without the other files. In the other files, 1,900 lines: the motions exist for all times; the two launches with the speed 2, which give the two windows; the faster star stays ahead; the area is kept; the argument of the patch |
| Rests on | no other result of this repository ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| On paper | points 2 and 3, and the theorem on the Lyapunov exponents. They use published theorems: McGehee, Neishtadt, Moser, Guardia, Martín and Seara, Katok and Strelcyn. For them Coq checks only the abstract form of the argument ([`coq/Oscillatory.v`](coq/Oscillatory.v)), where the conservation of the area and the continuity of the motions are hypotheses |
| With interval arithmetic | two motions of three equal masses, for point 3. The two launches have also been checked in this way, by two independent programs; the proof does not need them any more |
| Tests, not used in the proof | 464 paths of starts for Sitnikov's problem, 1,464 for the planar restricted problem and 24 for three equal masses: the length of a long trip never changes by more than one turn of the pair before the path meets an escape |
| Altered versions | 28, all rejected by Coq: twenty for point 1, eight for the abstract argument |
| What must be trusted | for point 1, Coq 8.18 with its usual axioms (real numbers, classical logic, choice), and nothing else. For the rest, the written proof, the quoted theorems and one C++ program |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`paper`](paper): the paper, its source and its figure.
- [`coq`](coq): `bash verify.sh` takes one minute, with Coq 8.18 and Coquelicot, and ten more for the altered versions. `Statement.v` is the statement, `Newton.v` ends the proof.
- [`numerics`](numerics): `lemma2.cpp` and `lemma2_capd.cpp` check the lemma on the windows, `equal_masses_capd.cpp` the statement on three equal masses; `tests` contains the tests and the programs of the figure.

## Where to look for a mistake

For point 1, in the definitions of [`coq/Statement.v`](coq/Statement.v): do they say what the sentence in words says? For the rest, first in Section 2 of the paper, "Long trips have the same length": everything else rests on this half page. Then in Section 3, for the other two problems, and in the two steps in italics of Section 4.
