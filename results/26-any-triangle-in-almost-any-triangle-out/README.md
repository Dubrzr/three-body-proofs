[All the results](../../README.md) | **XXVI. Any triangle in, almost any triangle out**

# XXVI. Any triangle in, almost any triangle out

**Three equal stars come from infinitely far away, in a plane, and they draw a triangle. Somebody chooses this triangle, whatever it is. They meet, then they go away for ever, drawing another triangle. Which ones are possible? Almost all of them: as close as you like to any triangle, there is one which is reached exactly, together with all its neighbours. And it is simple: two stars graze each other, then one of them grazes the third.**

## Statement

When three stars have a positive energy, they can fly apart for good, each with its own limit velocity. Seen from farther and farther away, they draw a fixed triangle, bigger and bigger: the positions divided by the time have a limit. The same is true in the distant past. The two triangles have the same energy, since energy is conserved.

**Theorem 1.** Three stars of the same mass, in a plane, attract one another as real ones do. Choose the energy, and a triangle A for the arrival. Choose also a triangle B for the departure, and a tolerance, as small as you like. Then there is a triangle B′, which looks like B within this tolerance, such that the three stars can come from infinity drawing A exactly, without any collision, and leave drawing exactly B′, or any triangle close enough to B′. In the language of mathematics: the set of the triangles that can be reached from A contains an open and dense set.

**Theorem 2.** They can go, exactly, from every equilateral triangle to every straight line with one star in the middle of the two others.

**Theorem 3.** For any three masses, two successive encounters are enough to go exactly from A to B, as soon as there is a triangle "in the middle", which shares one corner with A and another one with B, and no accident happens (seven pairs of directions must not be parallel).

The triangles are drawn up to a rotation: the theorems do not say in which direction the triangle of departure points.

![Three views of the same motion. Long before, an equilateral triangle. In the middle, the curved paths of the three stars, with a dashed circle around the first encounter and another one around the second. Long after, three stars on a straight line.](numerics/paths.png)

*A motion found by [`numerics/picture.py`](numerics/picture.py) with Newton's equations. Left: the three stars, seen from far away, long before they meet. Right: long after.*

## The question

This is the problem of *scattering*: throw three bodies at one another from very far away, and look at what comes out.

- Duignan, Moeckel, Montgomery and Yu ([2020](https://arxiv.org/abs/1910.05871)) call it the main problem of the subject: once the initial velocities are given, which final velocities can follow? They prove that, for a typical choice at the start, the possible ends fill at least a small region, near the motions in which the bodies hardly disturb one another.
- Maderna and Venturelli ([Annals of Mathematics, 2020](https://arxiv.org/abs/1908.09252)) ask whether three equal masses, in a plane, can come from an equilateral triangle and leave on a straight line (their Question 3). Theorem 2 answers yes.
- Montgomery made it a chapter of his book *Four open questions for the N-body problem*, under the title "Does a scattered beam have a dense image?" ([public draft](https://www.crm.cat/wp-content/uploads/2022/06/bookQ-copy.pdf), Open Question 4.1). For three equal stars in a plane, Theorem 1 answers yes for the triangles themselves. The question also asks for the direction in which the triangle points, and this part is still open here.

## What was known

- Two bodies: everything is known since Newton, and Rutherford used it to discover the nucleus of the atom.
- Isosceles triangles: Moeckel ([February 2026](https://arxiv.org/abs/2602.17506)) for motions without rotation, and result [XXV](../25-any-shape-in-any-shape-out) in space.
- Lie and Yu ([November 2026](https://arxiv.org/abs/2611.02781)) proved that every pair of shapes is possible, in a plane, for any number of bodies, when the attraction is replaced by a stronger one, which grows at least like 1/d³ at short distances. They write that the question remains largely open for the force of gravity.
- The idea of a chain of near-collisions is old. Poincaré imagined periodic motions of this kind, his "second species", and several authors proved that they exist: see for instance [Bolotin and MacKay](https://warwick.ac.uk/fac/sci/maths/people/staff/Robert_MacKay/bolmac.pdf) or [Bolotin and Negrini](https://arxiv.org/abs/1104.2288). Féjoz, Knauf and Montgomery ([2016](https://arxiv.org/abs/1606.01420)) studied the limit in which the bodies go straight ahead and bounce when they touch.
- What is new, as far as we know: two near-collisions are enough to go from any triangle to almost any other one, for the real force of gravity, without any collision; the answer to Question 3 of Maderna and Venturelli; and a proof without any gap, checked by a proof assistant.

## How it works

1. **From very far away, attraction is weak.** Look at the three stars from a great height: they go straight ahead at a constant speed, except when two of them pass very close to each other.
2. **An encounter can turn anything.** When two stars graze each other, their relative speed is the same before and after, but its direction can turn by any angle, depending on how close they pass. The third star, far away, feels nothing.
3. **Two encounters are enough.** First the stars 0 and 1 graze each other: the star 2 keeps the velocity which it has in the triangle A. Then the stars 1 and 2 graze each other: the star 0 already has the velocity which it will have in the triangle B. Between the two, the three velocities draw a triangle U "in the middle", which shares a corner with A and another one with B.
4. **A triangle in the middle always exists.** Which star is left out of the first encounter, and which one out of the second? There are six ways to choose. For three equal masses, at least one of them always gives a real triangle U. It is a lemma of plane geometry, with a proof of a few lines.
5. **From almost to exactly.** The real stars do not go straight ahead, and an encounter is not instantaneous. So one has to correct the aim: four numbers can be adjusted at the start (two for the triangle U, and by how much the stars miss each other at each encounter), and four numbers must be right at the end (two for each triangle). When each of the four numbers of the start goes from one end of its interval to the other, one of the four numbers of the end changes its sign. A theorem of Poincaré and Miranda, the big sister of "a continuous curve which goes from below to above must cross", then gives a start for which the four numbers are exactly right.

<details><summary>For specialists</summary>

Let q″ = ε∇U, with small ε, which is equivalent to large triangles by scaling. Put a = q₀ − q₁, b = q₂ − q₁, w = a′, u = b′. The start at t = 0 is a = W + iεβ′W, w = W, b = −P + iεβP, u = P: without attraction, the stars 0 and 1 would nearly meet at t = −1, the stars 1 and 2 at t = 1.

*One encounter.* Near t = 1, the angular momentum of the pair divided by ε tends to λ = −β|P|² + S, where S is the integral of the torque of the third star. The Laplace vector gives the outgoing relative velocity: Z(P, λ) = ((iτ − 1)/(iτ + 1))P, with τ = λ|P|/(m₁ + m₂) = cot(θ/2). All the estimates use only the energy of the pair, its angular momentum, its Laplace vector and the convexity of the square of its distance, with explicit constants. The case λ = 0, which is a collision, is kept out.

*After the encounter* the three distances grow at least like c(1 + t), provided that the limit motion has no other encounter. This is where the directions which must not be parallel come from. The velocities converge like 1/t, uniformly, so the limit velocities depend continuously on the start.

*Four equations.* For the triangle in the middle, X = |U₂|² and Y = |U₀|² (with Σm|U|² = 1) determine U up to a rotation and a reflection. The unknowns are X, Y, λ₁, λ₂. On the faces of a small box around the ideal values, the following quantities have the right signs: |A₂|² and |B₀|² divided by the energy, and the imaginary parts of the ratios which compare the actual directions to the wanted ones. Since the energy is the same in the past and in the future, the four equations give the two triangles exactly.

*Equal masses.* With Σ|A|² = Σ|B|² = 1, the triangle in the middle exists if and only if Q(x, y) = 4(x² + xy + y²) − 4(x + y) + 1 ≤ 0, where x is one of the |A_j|² and y one of the |B_i|², i ≠ j. Q is convex and is not positive on the square [1/6, 1/2]², each triangle has at least one square in [1/6, 1/2], and the remaining case, where the same number is the only good one for both triangles, follows from Q(y_i, y_j) ≤ 0. The accidents (deflection by 0 or π, U flat, a third encounter) are equations α + β cos θ + γ sin θ = 0 for the two angles of deflection: a small change of B avoids them.

</details>

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations: the three statements and all the definitions are in [`coq/Triangles.v`](coq/Triangles.v). 24 [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/Triangles.v`](coq/Triangles.v): the definitions and the three statements. [`coq/Fin26.v`](coq/Fin26.v): the theorems `any_triangle` and `equilateral_to_line`. [`coq/Deux26.v`](coq/Deux26.v): the theorem `two_encounters`.
- `coq/Kep.v`: one near-collision of two bodies which are slightly disturbed. `coq/Passage26.v` and `coq/Demi.v`: the same with a third body, and what happens after. `coq/Flot26.v` and `coq/Fam26.v`: the motion exists at all times, its limit velocities depend continuously on the start. `coq/Miranda.v`: the theorem of Poincaré and Miranda. `coq/Cote.v`, `coq/Cote2.v`, `coq/Milieu.v`, `coq/Croix.v`, `coq/Croix2.v` and `coq/Exact.v`: the box and the four equations. `coq/Couvre.v`: the lemma of plane geometry. `coq/Dense.v` and `coq/Ouvert.v`: how to avoid the accidents.
- [`numerics/aim.py`](numerics/aim.py): give it two triangles, it finds the start, then checks the motion with ordinary numbers and Newton's equations. [`numerics/picture.py`](numerics/picture.py): the picture above.

```
bash coq/verify.sh              # about ten minutes of computation; it also compiles some general tools of results XX and XXIII
python3 numerics/aim.py         # from an equilateral triangle to a straight line, then five pairs at random: a few seconds, needs numpy and scipy
python3 numerics/picture.py     # the picture above, needs matplotlib too
```

## Limits

- "Almost any triangle" leaves out some exceptions, for instance the exact mirror image of the triangle of arrival. They are not proved to be impossible: this method simply does not reach them.
- The direction of the triangle of departure is not chosen. With this method it cannot be: when the attraction is weak, a chain of encounters leaves only two free numbers, just enough for the shape of the triangle.
- Theorems 1 and 2 are for three equal masses. Theorem 3 is for all masses, but the triangle in the middle does not always exist when one of the masses is very small.
- These motions are very sensitive: the stars must be aimed with great precision, from far away. The theorem says that a good aim exists, not that it is easy.
