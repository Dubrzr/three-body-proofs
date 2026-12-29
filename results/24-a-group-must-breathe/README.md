[All the results](../../README.md) | **XXIV. To stay together is to breathe** | [web page](https://dubrzr.github.io/three-body-proofs/results/24-a-group-must-breathe/)

# XXIV. To stay together is to breathe

**Stars which stay together for ever cannot always be close to one another. They cannot always be far apart either. There is an exact border between "too close" and "too far apart", and they have to cross it.**

**Read the paper: [Every bounded solution crosses its virial hypersurface](paper/crossing.pdf)** (1 page).

## Statement

Take any number N of bodies, with any masses, in a space of any dimension. They attract one another as Newton says, they never collide, and their total energy is −h. Let U be the potential, that is, the sum of m<sub>i</sub>m<sub>k</sub>/r<sub>ik</sub> over the pairs. It is large when the bodies are close to one another. The border is the surface **U = 2h**.

1. **They must cross it.** If the bodies stay for ever in some ball, then either U is always equal to 2h, or U is above 2h at some times and below 2h at some others.
2. **Again and again.** In each direction of time, either such a group goes from one side to the other again and again, without end, or else its size tends to a limit.
3. **Nobody stays below.** Even a group which spreads without limit cannot keep U ≤ 2h for ever, in the past and in the future, unless U is always equal to 2h.

## The question

In [*Halfway between Heaven and Hell*](https://arxiv.org/abs/2603.18434) (March 2026), Richard Montgomery calls U = 2h the *virial hypersurface* of the energy −h. His Question 2 asks whether every bounded solution crosses it. He describes a way in which this could fail: a motion which leaves one relative equilibrium (a rigid rotation, for which U = 2h) and joins another one, with U above 2h all along.

The answer is **yes**: every bounded solution crosses it, unless it stays on it for ever. The motion described above cannot exist.

## The proof, in three lines

Let I be the size of the group (the moment of inertia, the sum of the m<sub>i</sub>|q<sub>i</sub>|²). The identity of Lagrange and Jacobi says that I″ = 2(U − 2h). If U were always at least 2h, the curve of I would never bend downwards. Such a curve, drawn for all time, either is flat or goes up without limit. If the group is bounded, it is flat, and U = 2h all the time.

The other side is the same with a curve which never bends upwards: either it is flat, or it goes down without limit, which is impossible since I is never negative.

## What was known

- The identity goes back to Lagrange and Jacobi, and the argument is of a classical kind. For periodic motions, Montgomery's article proves the crossing with averages. For bounded motions, the average of U is 2h, by a theorem of Pollard quoted in the article, and this does not forbid U to stay above 2h.
- The word "bounded" matters: Moeckel ([2026](https://arxiv.org/abs/2603.08833)) found motions of three bodies, which are not bounded, whose potential always stays above any number given in advance.
- For three bodies, a motion which stays on the border is a relative equilibrium (Moeckel, a computer-assisted proof of a conjecture of Saari).
- What is new, as far as we know: the remark that this settles the question. It is a small result, and the reader who wants to check it needs only the three lines above.

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations, for any number of bodies: the statements and all the definitions are in [`coq/Bodies.v`](coq/Bodies.v). Nine [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | no other result of this repository ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`paper/crossing.pdf`](paper/crossing.pdf): the statement, the proof and five remarks, on one page.
- [`coq/Bodies.v`](coq/Bodies.v): the definitions and the three statements. [`coq/Crossing.v`](coq/Crossing.v): the identity of Lagrange and Jacobi, then the theorems `every_bounded_motion_crosses`, `no_motion_stays_below` and `again_and_again`. [`coq/Bend.v`](coq/Bend.v) and [`coq/Settle.v`](coq/Settle.v): the curves which always bend the same way.

```
bash coq/verify.sh          # about ten seconds
```

## Limits

- The bodies never collide, and the motion is defined for all time.
- Nothing is said about the time between two crossings: it may be as long as one likes.
