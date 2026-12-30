[All the results](../../README.md) | **XLI. A perfect ring, or none** | [web page](https://dubrzr.github.io/three-body-proofs/results/41-a-perfect-ring-or-none/)

# XLI. A perfect ring, or none

**Stars placed around a circle can turn together, like a rigid ring, without ever changing their distances. If the centre of the circle is their centre of mass, this is possible in one way only: all the stars have the same mass, and they are evenly spaced. It is true for any number of stars.**

**Read the paper: [Centred co-circular central configurations are regular polygons: a short proof](paper/ring.pdf)** (3 pages).

This is not the first proof for Newton's law: see [what was known](#what-was-known).

## Statement

Take n masses in a plane, with n ≥ 2. They attract one another by Newton's law. The configuration is *central* when the attraction felt by each body points to the centre of mass, and is proportional to its distance to it. Then the whole figure can turn as a rigid body.

Suppose that all the bodies are at different points of one circle, and that the centre of this circle is their centre of mass. The configuration is central if and only if the masses are equal and the bodies are at the vertices of a regular polygon.

## The question

Alain Chenciner asked it twenty years ago, while studying dances where the bodies follow one another on a single curve: must they have the same mass? Rings are the simplest of these dances. It is also Problem 12 in the list of [Albouy, Cabral and Santos](https://arxiv.org/abs/1305.3191) (2012), which asks it for many laws of attraction.

## What was known

- For vortices in a fluid, whose influence decreases like 1/r: [Cors, Hall and Roberts](https://ddd.uab.cat/pub/artpub/2014/gsduab_3785/physicaD_a2014v280p44preprint.pdf) proved it in 2014, for every n.
- For Newton's law: n = 4 by Hampton (2005), n ≤ 6 by [Wang](https://arxiv.org/abs/2211.14820) (2022).
- **For Newton's law and every n, the first proof is that of [Chih-Yao Wu](https://hexagonmath.org/2610.00526v1), on 26 October 2026.** We found it after ours. The two proofs are different.
- What is new here, as far as we know: a shorter proof, checked by a proof assistant from the definition of the attraction. By hand, the same proof also works for the laws between those of vortices and of Newton, for every n (potentials 1/rᵅ with 0 < α ≤ 1).

## How it works

1. **The least dense place.** For each body, divide its mass by the gap which separates it from each of its two neighbours. Look at the smallest of all these numbers, and choose the unit of mass so that it is 1. At this place the mass is equal to the gap. Everywhere else, each mass is at least as large as the two gaps next to it.
2. **Two bodies are enough.** Write the balance of the two bodies on both sides of this gap. Combined in the right way, the equations say that a certain sum over all the other bodies is zero.
3. **Replace masses by gaps.** Each term of this sum has a weight, the mass of a body, which is at least its two gaps. This makes the sum larger than the same sum for an evenly spaced ring, which is zero, unless all the gaps are equal. So the ring is evenly spaced, and the masses are equal.

<details><summary>For specialists</summary>

On the unit circle, let f(x) = 1/(2 sin(x/2)). If body j is seen from body k at the angle x_kj ∈ (0, 2π), the equations are Σ m_j f(x_kj) = C and Σ m_j f′(x_kj) = 0 for every k. Let A be the body of the least dense place, of mass l equal to the gap l between A and the next body B. Let y_k be the angles from B to the other bodies, w_k their masses. The equation of A, minus that of B, minus l times the second equation of B, gives

Σ w_k [f(y_k + l) − f(y_k) − l f′(y_k)] + l² f′(l) + (m_B − l) f(l) = 0.

Now f is a mixture of the functions e^(−sx) + e^(−s(2π−x)), with the weight ν(s) = 1/(1 + e^(−2πs)). For one value of s, use φ(x) = x/(eˣ − 1) and ψ(x) = φ(x) + x. A mass w which is at least its two gaps p and q satisfies s w ≥ ψ(sp) − φ(sq), and the sum telescopes. If the gap b after B is at most l, every term which remains is non-negative. If b > l, the convexity of φ leaves (b − l) ∫ ν(s) [F′(sl) + e^(−2πs)(1 + sl)] ds, where F(x) = x²/(eˣ − 1), and an integration by parts shows that it is positive. For Newton's law on a straight line, the same integral is exactly zero: this law is the limit of the method.

</details>

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, for Newton's law and every n: `centred_circle_rigidity`, at the end of [`coq/Statement41.v`](coq/Statement41.v). Eight [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | no other result of this repository ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| What must be trusted | Coq 8.18 and its usual axioms: real numbers, classical logic, functional extensionality. No heavy computation |
| Reviewed by a specialist | no |
| New | no for the result, which is due to Chih-Yao Wu. Yes for this proof and for its check by a proof assistant, as far as we know |

## Files

- [`coq/Statement41.v`](coq/Statement41.v): the statement, with all its definitions. The file to read.
- `coq/Expo41.v`, `Ecarts41.v`: the inequality for one exponential. `coq/Images41.v`, `Bilan41.v`, `Fractions41.v`: from exponentials to the law of attraction on the circle.
- `coq/Coeur41.v`, `Densite41.v`, `Miroir41.v`: the least dense place. `coq/Tri41.v`, `Plan41.v`, `Chenciner41.v`: from the plane to the circle.
- `coq/Reciproque41.v`: regular polygons with equal masses are central configurations, so the theorem is not about nothing.

```
bash coq/verify.sh          # less than a minute
```

## Limits

The bodies must all be on one circle whose centre is the centre of mass. The theorem says nothing about the other central configurations.
