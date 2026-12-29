[All the results](../../README.md) | **XIX. Dropped from a right triangle** | [web page](https://dubrzr.github.io/three-body-proofs/results/19-the-pythagorean-problem/)

# XIX. Dropped from a right triangle

**Three stars of masses 3, 4 and 5 are released from the corners of a right triangle. In 1913 an astronomer tried to follow them by hand. The lightest one is thrown out for ever, and now a proof assistant has checked it.**

This is not the first proof: see [what was known](#what-was-known).

## Statement

The masses are 3, 4 and 5 (G = 1). They are released from rest at (1, 3), (−2, −1) and (1, −1). These are the corners of the right triangle with sides 3, 4 and 5, and each mass faces the side of the same length.

1. **No collision, ever.** The motion exists for all times, and no two bodies ever touch.
2. **The body of mass 3 leaves for ever.** Its distance to the centre of mass of the two others tends to infinity. For every time t ≥ 63 it is at least 10 + 2(t − 63).
3. **The two others stay together.** Their distance is bounded, and it is at most 3/2 for every t ≥ 63.
4. No other motion has this start.

## What was known

- Meissel looked at this triangle in 1893 and expected a periodic motion. Burrau followed it by hand and published his [inconclusive computation](https://ui.adsabs.harvard.edu/abs/1913AN....195..113B) in 1913.
- Szebehely and Peters followed it to the end on a computer in [1967](https://ui.adsabs.harvard.edu/abs/1967AJ.....72..876S): after many close encounters, the lightest body escapes. This was a simulation, without error bounds.
- **Three proofs with error bounds came out in December 2026, before this one**: by [Pablo Sousa](https://github.com/pablosousa7/burrau-three-body-escape) (10 December), [Abdulaziz Alsahali](https://github.com/Az1z-TheCoder/pythagorean-three-body-proof) (17 December, with the help of Claude) and [Ronak Patel](https://github.com/ronak14p/burrau-pythagorean-three-body-escape) (17 December). The last one also gives the closest approach and the final speed with many digits. We found them after our proof was written.
- Greg Laughlin treats this triangle and many others [in a wider project](https://github.com/oklo/pythagorean-burrau) (2026). His question is open: can a Pythagorean triangle, whatever its size, ever give a periodic motion?
- What is new here, as far as we know: the whole proof is checked by a proof assistant, from Newton's equations.

## How it works

1. **Following the dance.** Coq computes the motion with whole numbers, and each of them carries a bound of its error. It takes 2016 steps to reach the time 62.03. On the way the bodies 4 and 5 pass at 0.0004 from each other. An error made at the start is multiplied by about two billion at the end, so the numbers have sixty digits, and the neighbouring motions are followed too.
2. **Eight pieces.** The path is cut into eight pieces which are checked separately. Each one starts from a tiny cube, and Coq shows that all the motions starting in it end in the next cube.
3. **The farewell.** At the time 62.03 the body 3 is at 8.87 from the centre of the pair, and it goes away at the speed 2.72. The attraction of the two others slows it down, but never below the speed 2. As it leaves, the conservation of energy keeps the pair tight.
4. **Why the pair never collides.** Two bodies can only meet if their angular momentum vanishes. It is 0.336 when the body 3 leaves, and the tide raised by the body 3 can take away 0.08 at most, for ever.
5. **The past.** The bodies start from rest, so the past is the mirror image of the future.

<details><summary>For specialists</summary>

The state is made of two relative positions, their velocities and the inverses of the three distances, so that the equations are polynomial. No regularization is needed. One step uses a Taylor series of order about 70 for the centre, in fixed-point arithmetic with 200 bits, and a series of order about 20 for the differential, on a box transported by an approximate fundamental matrix.

Let S be the component of q₁ − (4q₂ + 5q₃)/9 along the fixed unit vector (12, 35)/37, and s = S − 5/6. While the distance r of the pair is at most 3/2, S″ ≥ −12/s², so S′² − 24/s does not decrease as long as S′ > 0. This gives S′ ≥ 2 for ever, and the energy then gives r < 3/2: the two bounds hold each other. The torque of the body 3 on the pair is at most (81/4)/s³, whose integral is at most (81/16)/s₀² = 0.08. A non-zero angular momentum and a bounded energy keep r away from 0, and the solution is continued for ever by a uniform local existence theorem.

</details>

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations: [`coq/PythagoreanProblem.v`](coq/PythagoreanProblem.v). Some [altered inputs](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [XV](../15-seven-questions): the engine which solves the equations with error bars ([the whole picture](../../README.md#how-the-proofs-rest-on-one-another)) |
| Second check | an [ordinary computation](numerics/pythagorean.py), and the three other proofs, reach the same conclusion |
| Reviewed by a specialist | no |
| New | no for the result, yes for the check by a proof assistant, as far as we know |

## Files

- [`coq/Statement19.v`](coq/Statement19.v): the definitions (Newton's law, Burrau's start, the distance that tends to infinity). It fits on half a page.
- [`coq/PythagoreanProblem.v`](coq/PythagoreanProblem.v): the theorem.
- `coq/V_1.v` to `coq/V_8.v`: the computation, in eight pieces. `coq/Cert.v`: the list of steps and the eight cubes.
- `coq/Fuite.v`, `coq/Fuite2.v`, `coq/Fuite3.v`: the farewell. The other files follow the motion and translate it back to the three bodies.
- [`numerics/pythagorean.py`](numerics/pythagorean.py): the ordinary computation, ten seconds, plain Python.

```
bash coq/verify.sh          # about half an hour on two cores
```

## Limits

- One start only. A slightly different triangle can have a different ending.
- The theorem says that the body 3 leaves at a speed of at least 2. The simulation gives about 2.17 in the end.
