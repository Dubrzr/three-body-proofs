[All the results](../../README.md) | **VIII. 2,375 dances checked one by one** | [web page](https://dubrzr.github.io/three-body-proofs/results/08-2375-catalogue-orbits/)

# VIII. 2,375 dances checked one by one

**Computers had found these dances. A simulation can be an illusion. Now each of them is proved to exist.**

## Statement

The 695 periodic orbits published by Li and Liao in 2017 for three equal masses and zero angular momentum exist, and so do 1,680 others found for this project. For each of them, a true collision-free solution, periodic up to rotation, passes within the stated distance of the computed one. They fall into 1,620 different reduced classes. In 17 of them the three bodies follow one and the same closed curve.

## What was known

The figure eight has been proved since 2000 (Chenciner and Montgomery). In December 2026, a first batch of 33 orbits of the same kind was proved with a similar method, and another paper proved 154 spatial periodic orbits. For the others we found no proof.

## Status

| | |
|---|---|
| Checked by Coq | no |
| Rests on | no other result of this repository ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Checked by | interval Newton method (Krawczyk test) on regularized equations |
| Second check | another program proved 319 of them independently, with the same periods |
| Reviewed by a specialist | no |
| New | partly known |

## Files

[`interval/`](interval): `certificats.txt` holds one line per orbit (word, initial state, radius of the box, period, contraction, smallest distance); `regu4.cpp` recomputes everything in about two hours on one core. The commands are in `LISEZMOI.txt`.

## Limits

The orbits were already found, and the method is classical. This is groundwork, not a new idea.
