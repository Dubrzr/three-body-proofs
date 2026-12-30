[All the results](../../README.md) | **XXVI. Any triangle in, almost any triangle out** | [web page](https://dubrzr.github.io/three-body-proofs/results/26-any-triangle-in-almost-any-triangle-out/)

# XXVI. Any triangle in, almost any triangle out

**Three stars come from infinitely far away, in a plane, and they draw a triangle. Somebody chooses this triangle, whatever it is. They meet, then they go away for ever, drawing another triangle. Which ones are possible? Almost all of them, whatever the three masses: as close as you like to any triangle, there is one which is reached exactly, together with all its neighbours. And it is simple: the stars graze one another, two by two. Two encounters are enough when the masses are comparable. When one star is light, it plays ping-pong between the two others.**

**Read the paper: [Scattering of three bodies: from any triangle to almost any triangle](paper/triangles.pdf)** (4 pages).

## Statement

When three stars have a positive energy, they can fly apart for good, each with its own limit velocity. Seen from farther and farther away, they draw a fixed triangle, bigger and bigger: the positions divided by the time have a limit. The same is true in the distant past. The two triangles have the same energy, since energy is conserved.

**Theorem 1.** Three stars of any masses, in a plane, attract one another as real ones do. Choose the energy, and a triangle A for the arrival. Choose also a triangle B for the departure, and a tolerance, as small as you like. Then there is a triangle B′, which looks like B within this tolerance, such that the three stars can come from infinity drawing A exactly, without any collision, and leave drawing exactly B′, or any triangle close enough to B′. In the language of mathematics: the set of the triangles that can be reached from A contains an open and dense set.

**Theorem 2.** Three stars of the same mass, in a plane, can go exactly from every equilateral triangle to every straight line with one star in the middle of the two others.

**Theorem 3.** For any three masses, two successive encounters are enough to go exactly from A to B, as soon as there is a triangle "in the middle", which shares one corner with A and another one with B, and no accident happens (seven pairs of directions must not be parallel).

The triangles are drawn up to a rotation: the theorems do not say in which direction the triangle of departure points. In space nothing changes, since two triangles can always be turned so that they lie in the same plane.

![Three views of the same motion. Long before, an equilateral triangle. In the middle, the curved paths of the three stars, with a dashed circle around the first encounter and another one around the second. Long after, three stars on a straight line.](numerics/paths.png)

*Three equal stars: two encounters. A motion found by [`numerics/picture.py`](numerics/picture.py) with Newton's equations. Left: the three stars, seen from far away, long before they meet. Right: long after.*

![A light star goes back and forth between two heavy ones, which move away from each other. Each time, it passes very close to one of them and is sent back to the other.](numerics/pingpong.png)

*Two equal stars and a third one, ten times lighter: the light star plays ping-pong. A motion found by [`numerics/picture2.py`](numerics/picture2.py) with Newton's equations.*

## The question

This is the problem of *scattering*: throw three bodies at one another from very far away, and look at what comes out.

- Duignan, Moeckel, Montgomery and Yu ([2020](https://arxiv.org/abs/1910.05871)) call it the main problem of the subject: once the initial velocities are given, which final velocities can follow? They prove that, for a typical choice at the start, the possible ends fill at least a small region, near the motions in which the bodies hardly disturb one another.
- Maderna and Venturelli ([Annals of Mathematics, 2020](https://arxiv.org/abs/1908.09252)) ask whether three equal masses, in a plane, can come from an equilateral triangle and leave on a straight line (their Question 3). They fix the two triangles completely, with the direction of the line. Theorem 2 gives these two exact shapes, but it does not choose the direction of the line. Result [XXIX](../29-any-triangle-in-any-triangle-out) chooses the direction, but there both triangles may move by a hair. So the exact question, with both at once, is still open.
- Montgomery made it a chapter of his book *Four open questions for the N-body problem*, under the title "Does a scattered beam have a dense image?" ([public draft](https://www.crm.cat/wp-content/uploads/2022/06/bookQ-copy.pdf), Open Question 4.1). For three stars, Theorem 1 answers yes for the triangles themselves. The question also asks for the direction in which the triangle points. Result [XXVIII](../28-the-same-triangle-turned-as-you-like) chooses it when the two triangles have the same shape. Result [XXIX](../29-any-triangle-in-any-triangle-out) chooses it for three equal stars and any two triangles which go round in the same sense, if both triangles may move by a hair. For other masses, it is still open.

## What was known

- Two bodies: everything is known since Newton, and Rutherford used it to discover the nucleus of the atom.
- Isosceles triangles: Moeckel ([February 2026](https://arxiv.org/abs/2602.17506)) for motions without rotation, and result [XXV](../25-any-shape-in-any-shape-out) in space.
- Lie and Yu ([November 2026](https://arxiv.org/abs/2611.02781)) proved that every pair of shapes is possible, in a plane, for any number of bodies, when the attraction is replaced by a stronger one, which grows at least like 1/d³ at short distances. They write that the question remains largely open for the force of gravity.
- The idea of a chain of near-collisions is old. Poincaré imagined periodic motions of this kind, his "second species", and several authors proved that they exist: see for instance [Bolotin and MacKay](https://warwick.ac.uk/fac/sci/maths/people/staff/Robert_MacKay/bolmac.pdf) or [Bolotin and Negrini](https://arxiv.org/abs/1104.2288). Féjoz, Knauf and Montgomery ([2016](https://arxiv.org/abs/1606.01420)) studied the limit in which the bodies go straight ahead and bounce when they touch.
- What is new, as far as we know: chains of near-collisions are enough to go from any triangle to almost any other one, for any three masses and for the real force of gravity, without any collision; the rule which says how many encounters are needed; motions from an exact equilateral triangle to an exact straight line, which is what Maderna and Venturelli ask, up to the direction of the line; and a proof without any gap, checked by a proof assistant.

## How it works

1. **From very far away, attraction is weak.** Look at the three stars from a great height: they go straight ahead at a constant speed, except when two of them pass very close to each other.
2. **An encounter can turn anything.** When two stars graze each other, their relative speed is the same before and after, but its direction can turn by any angle, depending on how close they pass. The third star, far away, feels nothing.
3. **When the masses are comparable, two encounters are enough.** First the stars 0 and 1 graze each other: the star 2 keeps the velocity which it has in the triangle A. Then the stars 1 and 2 graze each other: the star 0 already has the velocity which it will have in the triangle B. Between the two, the three velocities draw a triangle U "in the middle", which shares a corner with A and another one with B. There are six ways to choose the two stars which are left out. If no star is lighter than 42 % of another one, at least one of the six always gives a real triangle U. The proof takes three lines.
4. **When one star is light, it plays ping-pong.** The light star grazes the first big star, which sends it to the second one, which sends it back to the first one, and so on. A rebound works like a mirror: to come back exactly to the big star which it has just left, the light star must leave in the direction of a mirror image. So the whole game depends on one single number, the angle of the first throw, and each rebound changes the speeds a little more. After enough rebounds, the speeds are the right ones.
5. **How many rebounds?** All the shapes of triangles, seen up to size and rotation, form a sphere: the sphere of shapes. On it, each pair of stars has its point, where the two stars touch. Let D be the distance between the two points of the light star. A game with n + 1 encounters can go from A to B as soon as |r − s| ≤ nD ≤ 360° − r − s, where r is the distance from A to the point of the first encounter, and s the distance from B to the point of the last one (when n = 1, one also needs r + s ≥ D). The proof shows that a good n always exists: take the first one which is big enough, and it is never too big.
6. **From almost to exactly.** The real stars do not go straight ahead, and an encounter is not instantaneous. So one has to correct the aim: four numbers can be adjusted at the start (two for the triangle U, and by how much the stars miss each other at the first two encounters), and four numbers must be right at the end (two for each triangle). When each of the four numbers of the start goes from one end of its interval to the other, one of the four numbers of the end changes its sign. A theorem of Poincaré and Miranda, the big sister of "a continuous curve which goes from below to above must cross", then gives a start for which the four numbers are exactly right. Poincaré already used it in 1883, in his [first note on the three-body problem](https://fme.upc.edu/ca/arxius/butlleti-digital/pointcare/poincare_une_note.pdf).

<details><summary>For specialists</summary>

Let q″ = ε∇U, with small ε, which is equivalent to large triangles by scaling. Put a = q₀ − q₁, b = q₂ − q₁, w = a′, u = b′. The start at t = 0 is a = W + iεβ′W, w = W, b = −P + iεβP, u = P: without attraction, the stars 0 and 1 would nearly meet at t = −1, the stars 1 and 2 at t = 1.

*One encounter.* Near t = 1, the angular momentum of the pair divided by ε tends to λ = −β|P|² + S, where S is the integral of the torque of the third star. The Laplace vector gives the outgoing relative velocity: Z(P, λ) = ((iτ − 1)/(iτ + 1))P, with τ = λ|P|/(m₁ + m₂) = cot(θ/2). All the estimates use only the energy of the pair, its angular momentum, its Laplace vector and the convexity of the square of its distance, with explicit constants. The case λ = 0, which is a collision, is kept out.

*After the last encounter* the three distances grow at least like c(1 + t), provided that the limit motion has no other encounter. This is where the directions which must not be parallel come from. The velocities converge like 1/t, uniformly, so the limit velocities depend continuously on the start.

*Two encounters, comparable masses.* Suppose m_i m_j ≤ m_k(m₀ + m₁ + m₂) for each k. Let s_i = m_i²|A_i|² and t_i = m_i²|B_i|² be the squares of the sides of the two triangles of momenta, and H(s) = 2(s₀s₁ + s₁s₂ + s₂s₀) − s₀² − s₁² − s₂², which is sixteen times the square of the area (Heron). For i ≠ j, the triangle in the middle with the side i of B and the side j of A exists if and only if H ≥ 0 at the corresponding point w. Let w′ be the other point (side i of A, side j of B), and k the third index. Then

H(w) + H(w′) = H(s) + H(t) + 2(t_i − s_i)(t_j − s_j)(m_k(m₀ + m₁ + m₂) − m_i m_j)/(m_i m_j).

Since the energy is the same, Σ(t_i − s_i)/m_i = 0, so two of the three differences have the same sign. For these two indices the right-hand side is not negative, and w or w′ works. On the sphere of shapes, the condition on the masses says that the three points of binary collision are at least 90° apart from one another.

*Ping-pong.* Suppose now that m₀m₂ > m₁(m₀ + m₁ + m₂): the points of the pairs (0, 1) and (1, 2) are at a distance D < 90°. After the encounter of the second pair, the first pair meets again if and only if the new relative velocity of the second pair is the mirror image u′ = u − 2(u·w)/|w|² w, and then w′ = −ρw with ρ = 2ν(u·w)/|w|² − 1, ν = m₂/(m₁ + m₂), which must be positive. The angle ω between w and u is preserved. Normalize the lengths, |w| = √(m₂/(m₁ + m₂)) ℓ and |u| = √(m₀/(m₀ + m₁)) ℓ′. Then the successive lengths satisfy ℓ_{j+1} = 2cℓ_j − ℓ_{j−1}, with c = cos δ cos ω, δ = D/2, cos²δ = m₀m₂/((m₀ + m₁)(m₁ + m₂)). The number ℓ_j² + ℓ_{j+1}² − 2cℓ_jℓ_{j+1} is constant: it is the energy. So ℓ_j = sin(α + jγ)/sin γ with cos γ = c, for a suitable unit of speed. The first length is given by A, the last one by B, and one looks for γ ≥ δ. This gives the inequalities |r − s| ≤ nD ≤ 2π − r − s, with sin(r/2) = ℓ₀ sin δ, sin(s/2) = ℓ_n sin δ.

*A good n exists.* Let a be the smallest of the four distances from A and B to the two points. Say that it is the distance from A to the point of the pair p; let s_n be the distance from B to the point of p if n is even, to the other point if n is odd. Take the first n ≥ 1 with nD ≥ s_n − a. If n ≥ 2, then (n − 1)D < s_{n−1} − a, and s_{n−1} + s_n + D ≤ 2π, so nD < 2π − s_n − a. If n = 1 and a + s₁ < D, take n = 2. The other cases are symmetric.

*Four equations.* The unknowns are the two free numbers of the triangle in the middle of the first piece, and the angular momenta λ₁, λ₂ of the first two encounters. The equations are the two speed ratios and the two angles which compare the actual ends to the wanted ones. The sign of the last speed ratio, on two opposite faces, comes from the fact that ℓ_n is a strictly increasing function of ℓ₁ when ℓ₀ and the energy are fixed. In the Coq proof, a rebound is one step of an induction: if two functions of the state after the encounter control the rest of the motion, then two functions of the state before it do so too. Since the energy is the same in the past and in the future, the four equations give the two triangles exactly.

*Accidents.* Deflection by 0 or π, U flat, a third star in the way after the last encounter: these are equations α + β cos θ + γ sin θ = 0 for the angles of the first and of the last deflection. A small change of B avoids them. The intermediate rebounds need no care: their deflections are never 0 or π.

</details>

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations: the three statements and all the definitions are in [`coq/Triangles.v`](coq/Triangles.v). 33 [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [XXIII](../23-a-visitor-that-leaves-no-trace): general lemmas only: existence of motions, crossings ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/Triangles.v`](coq/Triangles.v): the definitions and the three statements. [`coq/Final27.v`](coq/Final27.v): the theorem `any_triangle`, for any three masses. [`coq/Fin26.v`](coq/Fin26.v): the theorem `equilateral_to_line`, and the case of comparable masses (`comparable_triangle`, with the rule of the 42 %, `comparable_42`). [`coq/Deux26.v`](coq/Deux26.v): the theorem `two_encounters`.
- Two encounters. `coq/Kep.v`: one near-collision of two bodies which are slightly disturbed. `coq/Passage26.v` and `coq/Demi.v`: the same with a third body, and what happens after. `coq/Flot26.v` and `coq/Fam26.v`: the motion exists at all times, its limit velocities depend continuously on the start. `coq/Miranda.v`: the theorem of Poincaré and Miranda. `coq/Cote.v`, `coq/Cote2.v`, `coq/Milieu.v`, `coq/Croix.v`, `coq/Croix2.v` and `coq/Exact.v`: the box and the four equations. `coq/Couvre.v`: the lemma of the triangle in the middle. `coq/Dense.v` and `coq/Ouvert.v`: how to avoid the accidents.
- Ping-pong (the names end with 27). `coq/Leg27.v`: one piece of the game, from the middle of a flight to the middle of the next one. `coq/Fut27.v`: what it means to control the future of a state. `coq/Pas27b.v`: one more rebound (`pas`). `coq/Base27b.v`: the last encounter (`base`). `coq/Joint27b.v`: gluing the past and the future. `coq/Viser27.v`: the four equations. `coq/Suite27.v`: the sequence of lengths. `coq/Chaine27.v` and `coq/Vise27.v`: the induction on the number of rebounds. `coq/Angles27.v`: a good number of rebounds always exists. `coq/Toutes27.v`: the sphere of shapes.
- [`numerics/aim.py`](numerics/aim.py): give it two triangles, for comparable masses; it finds the start, then checks the motion with ordinary numbers and Newton's equations. [`numerics/pingpong.py`](numerics/pingpong.py): the same for any masses, with as many rebounds as needed. [`numerics/picture.py`](numerics/picture.py) and [`numerics/picture2.py`](numerics/picture2.py): the pictures above.

```
bash coq/verify.sh                         # about half an hour of computation; it also compiles some general tools of results XX and XXIII
python3 numerics/aim.py                    # from an equilateral triangle to a straight line, then five pairs at random: a few seconds, needs numpy and scipy
python3 numerics/pingpong.py 3 1 0.1 1     # three pairs at random, for the masses 1, 0.1 and 1: one minute
python3 numerics/picture2.py               # the second picture above, needs matplotlib too
```

## Limits

- "Almost any triangle" leaves out some exceptions. They are not proved to be impossible: this method simply does not reach them.
- The direction of the triangle of departure is not chosen. With this method it cannot be: when the attraction is weak, a chain of encounters leaves only two free numbers, just enough for the shape of the triangle. Another method chooses the direction, up to a hair: result [XXVIII](../28-the-same-triangle-turned-as-you-like) when the two triangles have the same shape, result [XXIX](../29-any-triangle-in-any-triangle-out) for three equal stars.
- These motions are very sensitive: the stars must be aimed with great precision, from far away, and even more so when there are many rebounds. The theorem says that a good aim exists, not that it is easy.
