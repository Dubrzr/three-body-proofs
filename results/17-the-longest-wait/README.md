[All the results](../../README.md) | **XVII. The wait has a limit** | [web page](https://dubrzr.github.io/three-body-proofs/results/17-the-longest-wait/)

# XVII. The wait has a limit

**Three equal stars, launched without making them turn as a whole, always end up on a line, and then again, and again. How long can they make you wait? There is a limit, which depends only on their energy, and the record is held by a perfect triangle.**

## Statement

The three masses are equal (G = 1, masses 1), the centre of mass is at rest, the angular momentum is zero and the energy is −h, with h > 0. Put

T(h) = 3π / (√2 h^(3/2)).

1. A motion without collision and without alignment cannot last longer than T(h).
2. This is the best possible bound, for every h. Lagrange's equilateral triangle bursts out of a point, grows, stops, and falls back on the point. It is never aligned, and it lasts exactly T(h).
3. So, as long as there is no collision, every interval of time of length T(h) contains an alignment.
4. Between two consecutive alignments, the wait is strictly shorter than T(h).
5. Released from rest, the three bodies are aligned, or collide, after T(h)/2 at the latest. Here again the equilateral triangle, which falls straight to the centre, is the slowest of all the triangles with the same energy.

## What was known

- Montgomery proved that alignments always come: a bounded motion without triple collision has infinitely many of them ([2002](https://people.ucsc.edu/~rmont/papers/LeviS.pdf)), and every motion has at least one, except Lagrange's ([2007](https://arxiv.org/abs/math/0601269)). These theorems give no time.
- Tsygvintsev gave a time, for all masses (*On some collinear configurations in the planar three-body problem*, Nonlinearity 36, 2023, [arXiv:2211.02512](https://arxiv.org/abs/2211.02512), Theorem 2.1). For three equal masses it is 3π / h^(3/2), which is √2 times longer than T(h).
- What is new, as far as we know: the best possible time, for equal masses.

## How it works

The proof builds a **clock**. It is a number computed from the positions and the velocities at one instant, with two properties:

- it always lies between 0 and 3π/4;
- as long as the three bodies are not aligned, it goes forward at least as fast as (h/2)^(3/2) per unit of time.

A hand that never leaves a dial of length 3π/4 and always advances at that speed cannot run for longer than (3π/4) / (h/2)^(3/2), which is T(h). At each alignment, it jumps from the end of the dial back to the beginning. At rest, it is exactly in the middle: this is why the time from rest is halved.

On Lagrange's triangle the clock advances exactly at this speed, and goes from one end of the dial to the other. This is why nothing better is possible.

The formula of the clock was found by computer, by trial and error. That it advances fast enough comes down to a few inequalities between polynomials. Coq checks them by cutting the domain into boxes and computing on whole numbers.

<details><summary>The formula, for specialists</summary>

Let r be the square root of the moment of inertia, D twice the signed area of the triangle, and
b = r′/2, z = r D′/D − 4b, ω² = h/2, B = r (b² + ω²), λ = max(1, 2B − 2), c = (z + b)/(λω).
The clock is

Ψ = ¾ (π/2 − arctan c − c/(1 + c²)) + ω r γ/(1 + c²), with γ = λ⁻² (z (A₀ + A₁ r z²/(r z² + 9)) + b A₂).

For B ≤ 3/2, with w = 1 − 2B/3: A₀ = 439/500 − 4w/25, A₁ = 19/100 + 17w/100, A₂ = −37w/100.
For B ≥ 3/2, with u = 1 − 1/λ: A₀ = 439/500 + u(2/5 + 7u/25), A₁ = 19/100 − u(11/25 − 13u/50), A₂ = −u(37/50 + 34u/25).

The two facts used about the potential hold for every triangle with sides r₁, r₂, r₃: if V = r Σ 1/rᵢ and S = r³ Σ 1/rᵢ³, then S − V ≥ (97/25)(V − 3) and S − V ≥ (127/25)(V − 3) − 57/200, with equality at the equilateral triangle for the first one.

</details>

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations: [`coq/LongestWait.v`](coq/LongestWait.v). Some [altered inputs](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [XVI](../16-next-to-a-triple-collision): the equation of the area of the triangle, and what happens next to the equilateral triangle ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Second check | a [search by computer](numerics/longest_wait.c) among random motions climbs to 1.00000 times T(h) and stops there |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/Statement8.v`](coq/Statement8.v): the definitions (Newton's law, alignment, energy, angular momentum, T(h)). It fits on one page.
- [`coq/LongestWait.v`](coq/LongestWait.v): the five statements.
- `coq/Aff.v` to `coq/Ineg.v`: the inequalities between polynomials. `coq/Dyn1.v` to `coq/Fort.v`: the clock. `coq/Lagrange.v`: the equilateral triangle.
- [`numerics/longest_wait.c`](numerics/longest_wait.c): the search by computer.

```
bash coq/verify.sh          # about ten minutes on one core
```

## Limits

- The three masses are equal. This is not a detail: for unequal masses, the same search by computer finds motions which wait longer than Lagrange's triangle, by 2.7% for the masses 1, 1, 2 and by 3.4% for 1, 1, 10. We have no proof of this, and we do not know the best time in that case.
- The angular momentum is zero. Otherwise three bodies can turn for ever on an equilateral triangle, without a single alignment.
- The motion is followed up to its first collision. A collision of two bodies can be counted as an alignment, but the motion after the bounce is not treated.
