[All the results](../../README.md) | **IX. They all stop at the same time** | [web page](https://dubrzr.github.io/three-body-proofs/results/09-dropped-at-rest/)

# IX. They all stop at the same time

**Three motionless bodies are released. For infinitely many triangles, they fall, dance, stop together, and do it all again backwards.**

**Read the paper: [Answers to seven questions on brake orbits](../15-seven-questions/paper/seven-questions.pdf)** (7 pages).

## Statement

Three equal masses in the plane, released without velocity.

- For every integer k ≥ 17 there is a collision-free periodic motion with exactly k syzygies between two consecutive instants of rest (*periodic brake orbits*).
- For every infinite sequence e0, e1, … of nonnegative integers there is a collision-free motion starting at rest whose later syzygies group into blocks of 265 + 16 e_j. All these motions stay in one bounded region. If the sequence is not periodic, the three bodies are never at rest together again.
- The number of periodic brake orbits with k syzygies per half period grows at least exponentially along k = 265 + 578 m. The bounded aperiodic ones are uncountably many. Both kinds are found arbitrarily close to the start of each motion prescribed by a sequence.

## What was known

12,409 such periodic motions were known numerically. With binary collisions allowed, infinitely many were known in the isosceles problem (N.-C. Chen, Nonlinearity 26, 2013). On 18 December 2026, Hristov, Hristova, Montgomery and Trettel ([arXiv:2612.31057](https://arxiv.org/abs/2612.31057)) asked seven questions about brake orbits. Two of these are answered here for equal masses: there are infinitely many periodic ones without collision, and there are bounded aperiodic ones. The authors expected both answers.

Result [XII](../12-from-rest-to-rest) goes further: the whole reduced word between two rests can be chosen. Its [note](../12-from-rest-to-rest/paper/brake.pdf) also covers the present result. Result [XV](../15-seven-questions) answers another question of the same article.

## Status

| | |
|---|---|
| Checked by Coq | yes for k = 265 + 16 n, for the sequences and for everything about them |
| Rests on | [VI](../06-any-list-of-numbers): the theorem which puts passages end to end, like pieces of a railway ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Checked by validated numerics | the full statement, every k ≥ 17 |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/`](coq): 224 files. Statements in `ChuteLibre9.v`, `DicteeLibre9.v`, `Bornes9.v`, `Continuum9.v`, `Sensible9.v`, `Expo9.v`, `Dense9.v`, `Univers9.v`.
- [`interval/`](interval): `preuve.md` (in French) and the certified computations.

```
cd coq && sh verifier.sh     # one and a half to two hours on one core
```

## Limits

The full statement (every k ≥ 17) relies on validated numerics and on a proof of a few pages, not on Coq. The linear instability of the family checked by Coq is proved by hand from a contraction constant that Coq verified.
