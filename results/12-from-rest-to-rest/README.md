[All the results](../../README.md) | **XII. Choosing the dance, without a push** | [web page](https://dubrzr.github.io/three-body-proofs/results/12-from-rest-to-rest/)

# XII. Choosing the dance, without a push

**Place three motionless bodies and let them go. For any family of dances that you choose, there is a triangle from which they dance it, stop together, and go back.**

**Read the paper: [Brake orbits of three equal masses realizing every reduced syzygy word](paper/brake.pdf)** (4 pages).

A family is what remains of the sequence of syzygies once pairs of equal neighbours are erased, as in result [X](../10-every-family).

## Statement

Three equal masses in the plane, released without velocity.

For every finite word u in the letters 1, 2, 3 (even the empty word), there is a collision-free motion which is at rest at two consecutive instants 0 and P, and whose syzygies in between write a word that becomes u when pairs of equal neighbours are erased. The motion is then periodic: it goes back and forth between two triangles for ever. The hemisphere in which it starts, that is the orientation of the first triangle, can be chosen too. There are such motions with as many syzygies as one likes.

For every infinite sequence u0, u1, … of letters, there is a motion that starts at rest, and increasing numbers k_n, such that its first k_n syzygies reduce to u0 … u(n−1) followed by a fixed tail of 135 letters. If the sequence has no two equal neighbours, the three bodies are never all at rest again.

In other words, take the shape sphere minus the three binary collisions, and the paths whose end points are free to move in the open hemispheres. Every homotopy class of such paths is drawn by half a period of a *periodic brake orbit*.

Erasing is necessary: by result [I](../01-nobody-is-forgotten), each body is in the middle at least once between two stops.

## What was known

- With binary collisions allowed, infinitely many periodic brake orbits were known in the isosceles problem (N.-C. Chen, Nonlinearity 26, 2013).
- Without collision, 12,409 were known numerically for equal masses. Result [IX](../09-dropped-at-rest) gives infinitely many, with prescribed numbers of syzygies.
- Result [X](../10-every-family) prescribes the reduced word of periodic motions, but says nothing about rest.
- Brake orbits of three bodies are surveyed by Hristov, Hristova, Montgomery and Trettel ([18 December 2026](https://arxiv.org/abs/2612.31057)). We know of no earlier theorem that prescribes the reduced word between two stops.

## How it works

1. **Two mirrors in time.** A motion that starts at rest is its own reversal. Around the merry-go-round of result X there is a path that leads to rest. Go from rest to the merry-go-round, make any tour of figures, and go back to rest: the only motion that follows this route is symmetric at both ends, so it does stop at both.
2. **An equation in a group.** The tour can have any element of the group of result X. So one can solve for the tour which, with the way in and the way out, leaves exactly u.
3. **No other stop.** The route passes near rest again and again. If it really stopped a third time in between, that would be one more centre of symmetry. But one of the intervals between two such passages has a length that occurs only once, which rules it out.

## Status

| | |
|---|---|
| Checked by Coq | yes: `from_rest_to_rest` and `from_rest_for_ever` in `coq/EveryBrake.v`. Ten [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [X](../10-every-family): the whole proof of X, with a stop at both ends ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Simulated | one example, without boxes: 811 syzygies between two stops, all velocities below 10⁻¹⁰ at both. It tests the two stops, not the choice of a word. Short motions exist too: two of them, with 7 and 27 syzygies between two stops, both reduce to 3212313 |
| Recomputed | the words, by an independent program, for 70 words u |
| Reviewed by another instance of Claude | yes, on 25 December 2026: no error in the two theorems; its remarks on the text were taken into account |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`paper/brake.pdf`](paper/brake.pdf): a note of 4 pages, on this result and on result IX.
- [`coq/EveryBrake.v`](coq/EveryBrake.v): the two statements. Their definitions are there and in [`AllFamilies.v`](../10-every-family/coq/AllFamilies.v).
- The six other files are the proof. They need those of result X.

```
bash coq/verify.sh     # after ../10-every-family/coq/verify.sh ; less than a minute
```

## Limits

The masses are equal. The motions given by the proof are extremely long and unstable. The theorem says that no reduced word is excluded, not that a short motion writes it.
