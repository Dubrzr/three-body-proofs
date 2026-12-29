[All the results](../../README.md) | **XXXIII. The grip must loosen** | [web page](https://dubrzr.github.io/three-body-proofs/results/33-the-grip-must-loosen/)

# XXXIII. The grip must loosen

**Two twin stars turn around each other on a perfect circle. A third star arrives from very far away, passes through the middle of the circle, and in the end it goes away for ever and leaves the twins on a perfect circle again. Can the three stars stay, at every instant, at least as tightly packed as the twins were when they were alone? No, never. But they can come as close to it as one likes.**

![Three curves, for three visitors weighing 13, 4 and 1.3 per cent of a twin. A dashed line shows how tightly the twins are packed when they are alone. The three curves arrive just above the line, rise when the visitor goes through, then swing around the line and go below it at each turn: a lot for the heaviest visitor, very little for the lightest one.](numerics/grip.png)

*How tightly the three stars are packed, around the first passage, for three visitors which leave no trace. The lighter and slower the visitor, the less its curve goes below the line. But it always does.*

## Statement

As in result [XXIII](../23-a-visitor-that-leaves-no-trace), the twins have the same mass M. The visitor has any mass μ, and it stays on the vertical line through the centre of the twins: this is the *isosceles* three-body problem in space. The three stars attract each other.

The *potential* U tells how tightly the three stars are packed. It is a sum over the three pairs of stars: the product of the two masses, divided by their distance. For the twins alone, on a circle of radius a, it is U₀ = M²/2a.

Suppose that the visitor comes from infinity and goes back to infinity, above or below, after any number of passages. Suppose also that the twins come from a circle of radius a in the infinite past, that they join a circle again in the infinite future, and that there is no collision.

1. **The grip must loosen.** Whatever the masses and the energy, there is an instant at which U < U₀.
2. **As little as one likes.** Choose any M, any a and any ε > 0. For all the energies which leave little speed to the visitor at infinity, there is a visitor lighter than ε M for which such a motion exists, with U ≥ (1 − ε) U₀ at every instant.
3. **The exact threshold.** So, for a number c, there are such motions with U ≥ c U₀ at every instant if and only if c < 1.

## The question

In [*Halfway between Heaven and Hell*](https://arxiv.org/abs/2603.18434) (March 2026), Richard Montgomery asks (Question 5) whether such motions exist. Result [XXIII](../23-a-visitor-that-leaves-no-trace) says yes. He adds an option: can U also stay above 2m/a all the time?

The paper does not say whether this number 2m/a is the potential of the twins alone, or half of it. The three statements above cover the two readings.
- If 2m/a is the potential of the twins alone, the answer is **no**, whatever the masses and the energy.
- If 2m/a is half of it, the answer is **yes**, for a visitor which is slow enough and light enough. In this reading, the condition 2m/a > h of the question says exactly that the visitor keeps some speed at infinity.

## What was known

- In the plane, Moeckel ([2026](https://arxiv.org/abs/2603.08833)) proved that there are motions with a negative energy whose potential always stays above any number given in advance. In these motions, two of the stars stay very close to each other, and nothing asks them to be on a circle in the past and in the future.
- Result XXIII gave the motions, and the computer showed that U went below U₀ in all of them. Nothing said that it had to.
- What is new, as far as we know: the three statements above, and their check by a proof assistant.

## The idea of the proof

1. **The size of the trio.** Let I be the moment of inertia, which says how spread out the three stars are. Suppose that U never goes below U₀. An old identity, due to Lagrange and Jacobi, says then that the curve of I always bends upwards. So, once the trio has begun to grow, it can never shrink again.
2. **The first passage and the last one.** Result XXIII says that the twins are getting closer at the first passage. Played backwards, the film shows a motion of the same kind: so the twins are moving apart at the last passage. The two passages are different, and between them the visitor must stop at least once.
3. **The first stop.** This is the hard part: when the visitor stops for the first time after the first passage, the twins are already moving apart. So the trio is growing. Played backwards again, the film says that the trio is shrinking at the last stop. By point 1, this is impossible.
4. **Why the twins are already moving apart.** Suppose that they are not. Then the trio has been shrinking since the passage, so the twins have been closing in very fast. But the twins cannot close in for more than half a turn. So everything happens in less than half a turn, and the visitor, which went through at a high speed, has no time to stop: a certain quantity, positive at the passage, would have to become negative, and it cannot lose that much.
5. **As little as one likes.** A light and slow visitor brings little energy, so it cannot push the twins far from their circle: this is only the conservation of energy. It remains to find such a visitor which leaves no trace. Result XXIII finds one just above a critical mass, for each energy. We show that this critical mass tends to zero when the speed of the visitor at infinity tends to zero. Otherwise, there would be slower and slower visitors which are never stopped, and in the limit a visitor which goes through only once and leaves the twins on a circle. Result XXIII says that one passage is never enough.

No computer calculation is needed in this proof.

<details><summary>For specialists</summary>

Take the units in which the circle of the given angular momentum has radius 1, and the angle of the pair as a clock. Let r be the distance of the twins to the axis, z the height of the visitor above their plane, v = 1/r − 1, x = z/r, L = x′, q = (1 + x²)<sup>−1/2</sup> and η = 4μ/M. Then v″ + v = ηq³ and L′ = −x (v + 8q³)/(1 + v). The condition U ≥ U₀ reads (1 + v)(1 + ηq) ≥ 1. Let y = L(1 + v) − xv′, which is proportional to dz/dt, so that y′ = −(8 + η) x q³.

*At the first passage*: v ≥ 0 and v′ > 0 (result XXIII), and also L²(1 + v) ≥ 16 + η and L² ≥ 11 + 5/(1 + v). The first inequality comes from Ly − (16 + η) q, which does not decrease during the approach, the second one from L² + (1 − j) x² + 16 j (1 − q), where j = 1/(1 + v) at the passage.

*On the way out*, suppose that I′ ≤ 0 until the stop. With c = μ/(2M + μ), this gives v′ ≥ cxy ≥ 0 and 1 + v ≥ (1 + v₀)(1 + cx²)<sup>1/2</sup>. Since φ = v′ satisfies φ″ + φ ≤ 0 and φ > 0 at the passage, the angle is less than π. Let S = 1 + x² + L² and ψ = y/(8 + η) − Lq/S. Then ψ′ = xq (8q³ − 1)(1 + x² − L²)/((1 + v) S²). At the stop, ψ ≤ 0. Between x = 0 and x = √3 (where 8q³ = 1), ψ loses at most 2.1/((1 + v₀) L₀³). After that, S no longer decreases, and S ≥ B, where B = max(12, L₀² − 4). So ψ can decrease only if x² ≥ h, where h = B/2 − 1, and it loses at most (π − √3/L₀)/((1 + v₀)(1 + ch)<sup>1/2</sup> B). The sum is smaller than the value of ψ at the passage, for all the masses and all the speeds. The margin is smallest, 2 %, when μ → 0, L₀ = 4 and v₀ = 0.

*The slow visitors*: the motions whose pair comes from the circle, for the energies −M²/4a + e with e → 0 and a mass μ in a fixed compact set, stay in a compact set of states at a fixed height. If they were never stopped, a limit would have the energy of the pair alone, and dz/dt ≥ 0 for all time. Then z → ±∞, the kinetic energy of the visitor and the eccentricity of the pair tend to zero in both directions, and the statement about the first passage gives v′ > 0 for the film and for the film played backwards, at the same instant.

</details>

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations: the three statements are in [`coq/Grip.v`](coq/Grip.v), with the definitions of [`Visitor.v`](../23-a-visitor-that-leaves-no-trace/coq/Visitor.v). It uses only the four usual axioms of the real numbers in Coq. Thirty [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [XXIII](../23-a-visitor-that-leaves-no-trace): the two facts on the first passage, the motions which leave no trace and their critical mass ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/Grip.v`](coq/Grip.v): the statements. [`coq/Loosens.v`](coq/Loosens.v): the theorem `the_grip_must_loosen`. [`coq/Slightly.v`](coq/Slightly.v): the theorems `the_grip_loosens_slightly` and `the_exact_threshold`.
- `coq/Arrivee.v`: the first passage. `coq/Sortie.v` and `coq/Ineg.v`: the way out (point 4 above). `coq/Etreinte.v`: the whole film (points 1 to 3).
- `coq/Lent.v`, `coq/Zero.v` and `coq/Capture0.v`: a visitor which is slow enough is always stopped (point 5).
- [`numerics/grip.py`](numerics/grip.py): it sends visitors of many masses through the twins and measures when U goes below U₀, then it looks for light visitors which leave no trace. [`numerics/picture.py`](numerics/picture.py): the picture above.

```
bash coq/verify.sh             # less than a minute, after result XXIII (about five minutes)
python3 numerics/grip.py       # less than a minute, needs numpy and scipy
```

The program finds that, after the passage of a visitor which is not heavier than ten twins, U goes below U₀ after little more than half a turn. For three visitors which leave no trace, with the masses 0.135 M, 0.040 M and 0.013 M, the lowest value of U is 75.2 %, 92.0 % and 97.5 % of U₀.

## Limits

- In statement 2, the visitor has to be slow and light. When its mass or its speed is given in advance, the theorem does not say how close to U₀ the potential can stay.
- Only the isosceles problem: the twins have the same mass, and the visitor stays on the axis.
- The twins have to come from a circle and to join a circle. For elongated orbits, the twins alone already go above and below their mean potential at each turn, and the question would have to be asked in another way.
