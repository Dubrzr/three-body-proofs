[All the results](../../README.md) | **II. Nobody keeps the middle** | [web page](https://dubrzr.github.io/three-body-proofs/results/02-nobody-keeps-the-middle/)

# II. Nobody keeps the middle

**Whatever the masses, a body that is not strictly the lightest cannot keep the middle place for ever.**

## Statement

Three point masses m1, m2, m3 move in the plane under Newton's law, with zero angular momentum and negative energy. If m3 ≥ min(m1, m2), then every collision-free solution that is not on a line and is defined for all t ≥ t0 has infinitely many syzygies where body 3 is *not* in the middle.

Hence at least two of the three constant sequences 111…, 222…, 333… are never realized, for every choice of masses.

## What was known

We found no equivalent. Taken literally, the question whether all bi-infinite syzygy sequences are realized (Montgomery's Problem 4 in the list of Albouy, Cabral and Santos, 2012) therefore has a negative answer for all masses. The interesting question is the one where repeated letters are erased: see results [III](../03-a-refuted-conjecture) and [X](../10-every-family).

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations |
| Rests on | [I](../01-nobody-is-forgotten): the calculation of derivatives from Newton's equations ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Second check | exact integer arithmetic in plain Python |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/`](coq): 20 files, statements in `Final.v`. `LISEZMOI.txt` gives the order of compilation (about 45 minutes, 3 GB of memory).
- [`exact/`](exact): `verifie.py` checks the eight polynomials of the key inequality with integers only; `certificat.json` holds the 652 mean inequalities used for two of them.

```
cd exact && python3 verifie.py     # a few minutes, no library needed
```

## Limits

It is a clarification, not an answer to the main question. Nothing is said about the strictly lightest body.
