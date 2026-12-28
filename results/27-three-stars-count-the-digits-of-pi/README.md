[All the results](../../README.md) | **XXVII. Three stars count the digits of pi** | [web page](https://dubrzr.github.io/three-body-proofs/results/27-three-stars-count-the-digits-of-pi/)

# XXVII. Three stars count the digits of pi

**Two big stars rush towards each other. Between them, a tiny star goes back and forth: it grazes one, then the other, then the first one again. How many times can it cross before the meeting is over? 3 times, 31 times, 314 times, 3141 times: it depends on its weight, and these are the digits of π. Behind this game there is a law, which is true for any number of stars: during a meeting, the shape of a group never changes by more than half a turn.**

![Left: the positions of three stars on a line, as time goes by. Two big stars come close to each other, then go away; a light one zigzags between them, faster and faster, then slower and slower. Right: half a disc cut into 31 equal slices.](numerics/digits.png)

*Left: a motion with 31 crossings, computed with Newton's equations by [`numerics/count.py`](numerics/count.py). The first encounter and the last one are too far away to be drawn. Right: why 31.*

## Statement

Take a group of stars whose energy is positive: they come from far away, they meet, and in the end the group spreads for ever. When it is very spread out, it grows at a fixed speed, its *cruising speed*. The **meeting** is the time when the size of the group changes more slowly than that. Before the meeting, the group falls together at least as fast as the cruising speed. After it, the group flies apart at least as fast. (All the positions are measured from the centre of mass of the group.)

**Theorem 1 (half a turn).** Take any number of stars, two or more, with any masses, in a space of any dimension, with a positive energy and no collision. The meeting begins once and ends once. During the meeting, the shape of the group changes by less than half a turn in all. And half a turn is the right number: no smaller angle would do, even for three stars in a plane.

What does it mean for a shape to turn? Put all the positions of all the stars, multiplied by the square roots of the masses, into one long list of numbers. It is a vector in a big space. When the group only grows, this vector keeps its direction. When its shape changes, or when the group rotates, the direction moves and draws a curve on a sphere. The theorem says that this curve, during the meeting, is shorter than half of a great circle.

**Theorem 2 (the price of a crossing).** Take three stars of any masses m₀, m₁, m₂. Say that the star 1 *crosses* when it goes from the neighbourhood of one of the two others to the neighbourhood of the other one. Each crossing costs an angle γ, which depends only on the masses: cos γ = √(m₀m₂ / ((m₀ + m₁)(m₁ + m₂))).
- If n crossings cost more than half a turn, the star 1 never crosses n times during a meeting, in any motion.
- If they cost less than half a turn, there are motions in which it does, for every energy, and it passes as close to the other stars as you like, without any collision.

**Theorem 3 (the digits of π).** Two stars have the mass 1, and the third one has the mass 1/cos(1/10ᵏ) − 1. Then a crossing costs exactly 1/10ᵏ. So the greatest number of crossings during a meeting is the number written with the first k + 1 digits of π. This is true for every k.

| k | mass of the light star | greatest number of crossings |
|---|---|---|
| 0 | 0.85 | 3 |
| 1 | about 1/200 | 31 |
| 2 | about 1/20 000 | 314 |
| 3 | about 1/2 000 000 | 3141 |
| 4 | about 1/200 000 000 | 31415 |

The angles are measured as mathematicians do: half a turn is π.

## The proof of the law, in a few lines

Let q be the long vector of the positions, r its length, U the potential (the sum of the m<sub>i</sub>m<sub>k</sub>/r<sub>ik</sub>), h the energy and V = √(2h) the cruising speed. Newton's equations give two classical formulas:

- the energy: |q′|² = V² + 2U;
- the identity of Lagrange and Jacobi: (r²)″/2 = V² + U.

During the meeting |r′| < V, so one can write r′ = V sin ψ, with ψ between −90° and 90°. Let a = V cos ψ, and let w be the speed of the direction q/r on the sphere. The two formulas become

r²w² = a² + 2U   and   rψ′ = a + U/a.

Now (a + U/a)² = a² + 2U + U²/a² is at least a² + 2U. So w ≤ ψ′: the direction never moves faster than ψ. But ψ only goes from −90° to 90°. So the direction moves by less than 180°.

The rest is geometry. The shapes in which the stars 0 and 1 are at the same place, and those in which 1 and 2 are at the same place, are separated by the angle γ. To cross is to go from one to the other. To reach the greatest number, the light star plays ping-pong between the two others, as in result [XXVI](../26-any-triangle-in-almost-any-triangle-out).

**Newton's law is the border.** The same computation with an attraction which decreases like 1/d<sup>a+1</sup>, instead of 1/d², gives rψ′ = a₀ + (2 − a)U/a₀, where a₀ is the number called a above. For a ≤ 1 the law is still true. For a > 1 it becomes false as soon as the attraction is weak: the shape turns a little more than half a turn. The real force of gravity, a = 1, is the last case for which it holds. (This remark is not checked by Coq. [`numerics/half_turn.py`](numerics/half_turn.py) shows it on examples.)

## What was known

- In 2003, Galperin discovered that [two billiard balls and a wall count the digits of π](https://www.maths.tcd.ie/~lebed/Galperin.%20Playing%20pool%20with%20pi.pdf): when one ball is 100, 10 000, 1 000 000 times heavier than the other, the number of shocks is 31, 314, 3141. A film by 3Blue1Brown made it famous. Here there is no wall and there are no shocks: only three stars which attract one another. The reason is the same, an angle which fits a certain number of times into half a turn.
- For balls which go straight ahead between two shocks, such angles are already used to bound the number of shocks: [Gasiorek (2020)](https://arxiv.org/abs/1810.05777) computes them in a space of any dimension. When stars do not attract one another at all, the direction of the vector q draws exactly half of a great circle: see [Duignan, Moeckel, Montgomery and Yu](https://arxiv.org/abs/1910.05871) and [Féjoz, Knauf and Montgomery](https://arxiv.org/abs/1606.01420).
- Lie and Yu ([November 2026](https://arxiv.org/abs/2611.02781)) use the length of the same curve, and compare it to π, for forces stronger than gravity.
- What is new, as far as we know: the law of half a turn for the real force of gravity, for any number of stars, with the best constant; the exact number of crossings which three stars can make; and the digits of π in the three-body problem. The proof of the law is short: we would not be surprised if somebody had noticed it before, but we did not find it.

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations: the statements and all the definitions are in [`coq/Meeting.v`](coq/Meeting.v). 29 [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [XXVI](../26-any-triangle-in-almost-any-triangle-out), [XXIV](../24-a-group-must-breathe): the chain of encounters between two big stars and a light one (XXVI), the definitions for any number of bodies and the study of curves (XXIV) ([the whole picture](../../README.md#how-the-proofs-rest-on-one-another)) |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/Meeting.v`](coq/Meeting.v): the definitions and the statements. The general definitions, for any number of bodies, are those of result XXIV: [`Bodies.v`](../24-a-group-must-breathe/coq/Bodies.v).
- [`coq/HalfTurn.v`](coq/HalfTurn.v): the law (`half_turn`). [`coq/NeverMore.v`](coq/NeverMore.v): the price of a crossing, and why the star 1 never crosses more often (`never_more`).
- [`coq/Reached.v`](coq/Reached.v): the greatest number is reached (`reached`). It rests on `coq/Approche28.v` (before an encounter, the stars stay as close as one likes to a straight line), `coq/Visite28.v`, `coq/Trans28.v`, `coq/Pas28.v`, `coq/Chaine28.v`, `coq/Viser28.v`, `coq/Chemin28.v` and `coq/Joint28.v`: this is the ping-pong of result XXVI, where the encounters are now counted.
- [`coq/PiIrrational.v`](coq/PiIrrational.v): π is not a quotient of two whole numbers. It is needed so that the count is right for every k. [`coq/Digits.v`](coq/Digits.v): the theorems `digits_of_pi`, `first_digits` (3, 31, 314, 3141, 31415, 314159) and `sharp` (half a turn is the best constant).
- [`numerics/count.py`](numerics/count.py): it solves Newton's equations and counts 3, 31 and 314. [`numerics/half_turn.py`](numerics/half_turn.py): it measures the turn of the shape for motions taken at random. [`numerics/picture.py`](numerics/picture.py): the picture above.

```
bash coq/verify.sh                  # three minutes, after the tools of result XXVI, which take half an hour the first time
python3 numerics/count.py           # half a minute, needs numpy and scipy
python3 numerics/half_turn.py       # a few seconds
```

## Limits

- The count is made during the meeting. The theorems say nothing about what happens outside of it. Stars which stay tied to one another for a long time may cross more often.
- "In the neighbourhood" has a precise meaning: the distance is at most η times the distance between the stars 0 and 2. The upper bound holds as soon as η is small enough, the same η for all the motions. The lower bound holds for every η.
- To cross 314 times, the light star must be aimed with a precision that no machine will ever have. The theorem says that a good aim exists.
