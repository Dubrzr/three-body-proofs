[All the results](../../README.md) | **VII. Going ever farther, and always coming back** | [web page](https://dubrzr.github.io/three-body-proofs/results/07-ever-farther-and-back/)

# VII. Going ever farther, and always coming back

**One body leaves as if for ever, comes back, leaves even farther, and never stops.**

## Statement

Three equal masses, zero angular momentum, energy −1. There is an integer M (362 985 is enough) such that every bi-infinite sequence of integers m_k ≥ M without two consecutive even terms is realized by a collision-free solution made of successive excursions. During the k-th excursion one body goes away and comes back, and the two others pass in the middle in turn, exactly m_k times. After an odd m_k the previous traveller leaves next; after an even m_k the third body does.

Unbounded sequences give *oscillatory* motions. All combinations of bounded, oscillatory, parabolic and hyperbolic behaviour in the past and in the future occur.

Result [XX](../20-any-past-any-future) gives the same sixteen combinations in space, with a rotation, and it is checked by Coq.

## What was known

Guardia, Martín, Paradela and Seara (2022) proved the existence of oscillatory motions for all masses except three equal ones. This is the missing case. For small nonzero angular momentum, Moeckel treated almost all masses in 2007, and noted that a useful condition had never been verified directly: the computation verifies it here. Tanikawa and Umehara announced such motions in 1998 from simulations.

## Status

| | |
|---|---|
| Checked by Coq | **no** |
| Rests on | no other result of this repository ([the whole picture](../../README.md#how-the-proofs-rest-on-one-another)) |
| Checked by | validated numerics and a proof of a few pages |
| Second check | another program, from Newton's equations in Cartesian coordinates |
| Reviewed by a specialist | no |
| New | as far as we know |

Together with the full statement of result IX, this is the least checked result. A review by another AI instance found an error in the first statement (a parity condition was missing) and a gap in the first proof. Both were fixed.

## Files

[`interval/`](interval): `preuve.md` (the proof, in French), `fenalg.cpp` (the certified computation), `lointain.py` (the far region and the final conditions). About five minutes on one core; the commands are in `LISEZMOI.txt`.

## Limits

The masses are exactly equal and the angular momentum exactly zero. Two consecutive even numbers are not excluded: the method says nothing about them.
