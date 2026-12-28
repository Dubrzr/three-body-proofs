[All the results](../../README.md) | **XXV. Any shape in, any shape out** | [web page](https://dubrzr.github.io/three-body-proofs/results/25-any-shape-in-any-shape-out/)

# XXV. Any shape in, any shape out

**Three stars come from infinitely far away. They draw a triangle, smaller and smaller. They meet, swing around one another, and go away for ever, drawing a triangle which gets bigger and bigger. Somebody chooses the first triangle, somebody else chooses the last one. Can we aim well enough to go from one to the other? Yes, always, if the triangles are isosceles, if two of the stars are twins, and if the third one is not heavier than they are.**

## Statement

The twins have the same mass M. The third star, of mass μ, stays on a vertical line, and the twins remain symmetric to each other with respect to this line: this is the *isosceles* three-body problem in space. The three stars attract one another as real ones do.

When the energy is positive, the three stars finally fly apart, each with its own limit velocity. Seen from farther and farther away, they draw a fixed triangle, bigger and bigger: the positions divided by the time have a limit. The same is true in the distant past.

**Theorem.** Choose the masses with 0 < μ ≤ M, the energy h > 0, and an angular momentum J which is not zero and not too big: hJ² ≤ μM⁴/512. Choose two isosceles triangles of that energy, whatever they are: tall, flat, pointing up or down. Then there is a motion without any collision, with this energy and this angular momentum, which comes from infinity drawing the first triangle and goes back to infinity drawing the second one.

**A particular case.** Three equal stars can come from infinity drawing an equilateral triangle, and go back to infinity on a straight line, one of them exactly in the middle of the two others.

## The question

This is the problem of *scattering*: throw three bodies at one another from very far away, and look at what comes out.

- Duignan, Moeckel, Montgomery and Yu ([2020](https://arxiv.org/abs/1910.05871)) ask which final velocities can follow given initial velocities. They prove that, for a typical choice at the start, the possible ends fill at least a small region.
- Maderna and Venturelli ([Annals of Mathematics, 2020](https://arxiv.org/abs/1908.09252)) ask how big the set of all pairs (shape in the past, shape in the future) is (their Question 2). They also ask whether three equal masses, in a plane, can come from an equilateral triangle and leave on a straight line whose direction is given too (their Question 3).
- Montgomery made it a chapter of his book *Four open questions for the N-body problem*: once the shape of arrival is chosen, are the possible shapes of departure dense, that is, can one get as close as one likes to any of them? (Open Question 4.1 in the [public draft](https://www.crm.cat/wp-content/uploads/2022/06/bookQ-copy.pdf)).

For the motions which stay isosceles, the answer given here could not be better: one does not only get as close as one likes to any isosceles triangle, one reaches it exactly. For motions which are not symmetric, three stars of any masses, in a plane, reach almost every triangle: this is result [XXVI](../26-any-triangle-in-almost-any-triangle-out).

## What was known

- Moeckel ([February 2026](https://arxiv.org/abs/2602.17506)) studied the same problem when the three stars do not rotate, and stay in one plane. The twins then fall on each other, and each of these collisions has to be replaced by a bounce. He finds that essentially all the final shapes occur when the third mass is between about 0.38 and 2.66 times that of a twin. One step relies on a numerical observation.
- Lie and Yu ([November 2026](https://arxiv.org/abs/2611.02781)) proved that every pair of shapes is possible, in a plane, for any number of bodies, when the attraction is replaced by a stronger one, which grows at least like 1/d³ at short distances. They write that the question remains largely open for the force of gravity.
- What is new, as far as we know: the case of space, with a rotation and without any collision; all the masses of the third star up to that of a twin; no exceptional shape; and a proof without any gap, checked by a proof assistant.

## How it works

1. **A square of launches.** Each point of a square is a way to throw the three stars. For each launch, we look at two numbers: how fast the third star climbs, compared with the twins, in the distant past, and how fast it climbs in the distant future. Once the energy is known, the first number gives the triangle of arrival, and the second one the triangle of departure.
2. **A complete turn.** On the edge of the square, the third star comes or goes so fast that nothing is left for the twins, which remain a couple. On one side it comes from below in this way, on the next side it leaves by the top, then it comes from above, then it leaves by the bottom. So, when the launch goes once around the edge of the square, the pair of numbers goes once around the set of all the pairs which we want to reach.

   <img src="numerics/square.png" width="450" alt="A square inside a frame of four colours. Inside, yellow curves and blue curves cross one another.">

   *The square for three equal masses, drawn by [`numerics/square.py`](numerics/square.py). The frame has one colour for each side of the turn. Along a yellow curve the triangle of arrival is always the same, along a blue curve it is the triangle of departure: where a yellow curve and a blue one cross, there is a launch which goes from one to the other. The thick curves are those of three stars in a row. In the grey part, the third star comes or goes too fast, and the twins remain a couple.*
3. **Then the inside contains everything.** Stretch a rubber sheet over a hoop, and wind the hoop once around a pole: the pole must go through the sheet. In the same way, each pair (triangle of arrival, triangle of departure) is reached somewhere inside the square. The proof colours the corners of finer and finer chessboards with three colours, and counts. The idea is due to Sperner, 1928.
4. **The computation.** The four sides of the edge are the same one, seen in a mirror or played backwards. So a single side is enough. It is cut into small pieces, for all the masses of the third star at once, and Coq follows each piece step by step, with every rounding error bounded, until the third star has escaped for good. This takes 13,617 steps.
5. **Why there are always two triangles.** With a positive energy, the size of the trio first decreases, then increases: there is one encounter, and only one. After it, the speed of the third star changes less and less, and the twins, if they have some energy left, fly apart along a straight line.

<details><summary>For specialists</summary>

Let r be the distance of the twins to the axis, z the height of the third body above their plane, m = μ/M, κ² = m/(2+m), in units where the circle of angular momentum J has radius 1 and the energy is e = 1/2 + η. With p = r′ and w = z′,

(p² + (1/r − 1)²)/2 + κ²w²/2 − 4m(r² + z²)<sup>−1/2</sup> = e, η = mε with 0 < ε ≤ 1/256.

*Limits.* G = r² + κ²z² satisfies G″ ≥ 4η, and |w′| ≤ 4(2+m)/G. So w has limits ω<sub>−</sub>, ω<sub>+</sub> at both ends, which depend continuously on the start. If κ²ω² < 2η, the twins separate with the limit speed (2η − κ²ω²)<sup>1/2</sup> and a limit direction. If κ²ω² > 2η, they stay bound. The aim is to reach every (ω<sub>−</sub>, ω<sub>+</sub>) in the square Q = [−W, W]², W² = 2η/κ².

*The loop.* Let B be a start at rest in the plane r, z (p = w = 0), above the pair, from which the third body leaves below with the pair bound, in both directions of time: (ω<sub>−</sub>, ω<sub>+</sub>)(B) = (b, −b), b > W. Let P be a start with p = z = 0 from which it passes with the pair bound: (ω<sub>−</sub>, ω<sub>+</sub>)(P) = (c, c), c > W. An explicit arc joins B to P inside the set {ω<sub>−</sub> > W}: this is what the computation certifies. The reversal of time and the reflection up-down give three other arcs, and the four of them form a loop along which (ω<sub>−</sub>, ω<sub>+</sub>) turns once around Q. The loop bounds an explicit disc in the energy surface, so Q is covered, its boundary included.

*Small masses.* With g = (p² + (1/r − 1)² − 1)/m, the energy equation reads w²/(2+m) = 8(r² + z²)<sup>−1/2</sup> + 2ε − g. In the coordinates (p, g, w) or (p, g, z) nothing is singular when m tends to 0. This is why the certificate, made of polynomials of degree 4 in three parameters (place on the arc, energy, mass), can treat all the masses 0 < μ ≤ M and all the energies at once, with 438 cells.

</details>

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations: the two statements and all the definitions are in [`coq/AnyShape.v`](coq/AnyShape.v). 22 [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [XXIII](../23-a-visitor-that-leaves-no-trace): the equations of the isosceles problem in space, and polynomials which carry an error bar ([the whole picture](../../README.md#how-the-proofs-rest-on-one-another)) |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/AnyShape.v`](coq/AnyShape.v): the definitions and the two statements. [`coq/Scatter.v`](coq/Scatter.v): the theorems `any_shape_in_any_shape_out` and `from_equilateral_to_line`.
- `coq/Asy.v`, `coq/Fin25.v`, `coq/Contf.v` and `coq/Asym25.v`: what happens far away. `coq/Damier.v`: the chessboard. `coq/Depart25.v` and `coq/Carre25.v`: the square of launches. `coq/Pas25.v`, `coq/Cellule.v`, `coq/Route.v` and `coq/Cert*.v`: the certified computation. `coq/Newton25.v` and `coq/Infini25.v`: from the reduced variables to Newton's equations.
- [`numerics/aim.py`](numerics/aim.py): give it two shapes, it finds the launch with the idea of the proof, then checks the motion with ordinary numbers and Newton's equations. [`numerics/square.py`](numerics/square.py): the picture above.

```
bash coq/verify.sh              # about 35 minutes of computation, shared between the cores; it also compiles some general tools of results XX and XXIII
python3 numerics/aim.py         # half a minute, needs numpy and scipy
python3 numerics/aim.py 1 0.7071 0     # three equal masses, from an equilateral triangle to a straight line
python3 numerics/square.py      # the picture of the square, half a minute, needs matplotlib too
```

## Limits

- Only isosceles triangles, and motions which stay symmetric at all times. For all triangles, see result [XXVI](../26-any-triangle-in-almost-any-triangle-out).
- The direction of the base of the first triangle can be chosen, but the theorem does not say in which horizontal direction the twins leave.
- The third star is not heavier than the twins, and the angular momentum is small. The number 512 is not the best possible one.
- Question 3 of Maderna and Venturelli is about motions in a plane. The motions found here live in space. For a plane, see result [XXVI](../26-any-triangle-in-almost-any-triangle-out): it reaches the exact shapes, but it does not choose the direction of the line.
- These motions are very sensitive to the launch: in the examples of the program, an error of one millionth on the launch can change the final triangle by up to half a per cent.
