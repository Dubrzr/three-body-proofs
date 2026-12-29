[All the results](../../README.md) | **XVIII. There is only one figure eight** | [web page](https://dubrzr.github.io/three-body-proofs/results/18-only-one-figure-eight/)

# XVIII. There is only one figure eight

**Three equal stars can chase one another for ever on a curve shaped like an 8. It is the most famous dance of the three-body problem. Is there a second one, hidden somewhere? No: for each period, there is exactly one.**

**Read the paper: [There is only one figure eight](paper/only-one-figure-eight.pdf)** (5 pages).

## Statement

The three masses are equal (G = 1, masses 1) and the motion takes place in the plane. A **figure eight** of period P is a motion with exactly the properties (i), (ii) and (iii) of the theorem of Chenciner and Montgomery, and one more.

- The three bodies follow the same curve q, one third of the period apart: they are at q(t), q(t + P/3) and q(t + 2P/3).
- The sum of these three points is zero: the centre of mass stays at the origin.
- The curve is symmetric: with q = (x, y), q(t + P/2) = (−x(t), y(t)) and q(−t + P/2) = (x(t), −y(t)).
- The bodies are not aligned for 0 < t < P/6. (The symmetries force an alignment at 0, and then every P/6.)

1. For every P > 0, a figure eight of period P exists.
2. It is unique: two figure eights of period P are the same curve, run in the same way, up to the reflections in the two axes.
3. More precisely, one twelfth of the motion is enough. Take any motion whose centre of mass is at rest, which starts with a **crossing** (one body is the midpoint of the two others, which have the same velocity) and ends with a **symmetric isosceles triangle** (the apex moves at right angles to the axis, and the two other bodies move apart, or closer, at right angles to the base), without any alignment in between. Then this motion is one twelfth of the figure eight. There is no other one, up to the scale, the place, the orientation, and the names of the two outer bodies. Nothing is assumed about what happens before or after, and in particular the motion is not supposed to be periodic.

At the crossing, with the bodies at −1, 0 and 1 on a line, the outer bodies have the velocity (p, q) and the middle one (−2p, −2q), with p ≈ 0.34711689 and q ≈ 0.53272495. The period is then about 6.3259140.

## What was known

- The figure eight was found on a computer by Moore ([1993](https://doi.org/10.1103/PhysRevLett.70.3675)), and Chenciner and Montgomery proved that it exists ([2000](https://arxiv.org/abs/math/0011268)), by minimising the action.
- Kapela and Zgliczyński proved its existence again with computer assistance, and showed that no other figure eight is very close to it ([2003](https://arxiv.org/abs/math/0304404)).
- For another law of attraction, 1/r³ instead of 1/r², Montgomery proved that the eight is unique ([2004](https://arxiv.org/abs/math/0405014)). That work began as an attempt on Newton's law. For Newton's law, he and Fujiwara wrote in 2005 that "showing the unicity of the Newtonian eight remains an open problem" ([Pacific J. Math. 219](https://msp.org/pjm/2005/219-2/pjm-v219-n2-p05-s.pdf)).
- In December 2026, Stavriianov proved with interval arithmetic that the figure eight is the only *minimiser* of the action among the curves with these symmetries ([arXiv:2612.12537](https://arxiv.org/abs/2612.12537)). He points out that his theorem does not say that the eight is the only periodic motion of its shape.
- What is new, as far as we know: the uniqueness among all the motions with these symmetries and no extra alignment, whether they minimise something or not, and the fact that everything, existence included, is checked by a proof assistant.

## How it works

1. **Two numbers.** At a crossing, once the scale is fixed, only two numbers are left: the speed p of the outer bodies along the line, and their speed q across it. The energy, 3(p² + q²) − 5/2, must be negative: otherwise the moment of inertia, which is not changing at the crossing, could never stop changing again. Exchanging the two outer bodies changes p into −p. So all the possible starts lie in a quarter of a disc.
2. **One moment.** At the end of the arc, the area of the triangle is not changing. But between two alignments, the area can stop growing only once. So for each start there is a single moment to look at.
3. **729 tiles.** Seen in the plane of p and q², the region of the possible starts is cut into 729 rectangles and one tiny square. On each rectangle, a certified computation follows all the motions at once until the area stops growing, and shows that the triangle is not the right one, or that the velocities are not.
4. **The last square.** It has a side of 1/1024 and surrounds the eight. There, the conditions depend on the start and on the time almost linearly. The computation bounds by how much two motions can differ, and it follows that two eights in this square are equal. On a smaller square, the same bound gives the existence, by a fixed point argument.
5. **Unfolding.** Reversing the time at the crossing, and again at the isosceles triangle, unfolds the arc into the whole eight.

<details><summary>For specialists</summary>

The variables are the relative positions, with the transverse components divided by q, and the inverses of the three distances, so that the equations are polynomial and depend on λ = q². Let D be twice the signed area. Between two syzygies D″ has the sign opposite to that of D whenever D′ = 0 (this uses zero angular momentum, which holds at a crossing), hence the single moment T(p, λ).

On a rectangle, the solution is a polynomial in p, λ and t with a bounded remainder, computed with a Taylor method in fixed-point arithmetic. A rectangle is excluded if I′ ≠ 0 at T, or if, for each of the three possible apexes, either the two sides are different or the base is changing.

In the square, let Φ(p, λ, t) = (D′, I′/2, 1/r₁₂ − 1/r₂₃). For two points a and b, Φ(a) − Φ(b) = M (a − b), where the columns of M are obtained by integrating the linear equation satisfied by the difference of two solutions. The computation encloses M and shows ‖Id − CM‖ ≤ 9/10 for a fixed matrix C, in a norm adapted to the square (half-width 2⁻¹¹ in p and in λ). On a square of half-width 2⁻¹³ the bound is 1/2, and CΦ is small enough at the centre.

</details>

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations: [`coq/TheFigureEight.v`](coq/TheFigureEight.v). Some [altered inputs](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [XVI](../16-next-to-a-triple-collision), [XVII](../17-the-longest-wait): the equation of the area of the triangle, and the program which follows a whole tile of starts at once (XVI), general facts on a motion of three equal bodies (XVII) ([the whole picture](../../README.md#how-the-proofs-rest-on-one-another)) |
| Second check | an [ordinary computation](numerics/figure_eight.py), without Coq, sweeps the whole map of starts and finds the conditions satisfied at one place only |
| Reviewed by a specialist | no |
| New | as far as we know, for the uniqueness |

## Files

- [`coq/Statement9.v`](coq/Statement9.v): the definitions (Newton's law, crossing, symmetric isosceles triangle, figure eight). It fits on one page.
- [`coq/TheFigureEight.v`](coq/TheFigureEight.v): the five statements.
- [`coq/NeededConditions.v`](coq/NeededConditions.v): two weaker statements, without the exchange of the outer bodies, or without the condition on alignments, are proved to be false.
- `coq/Huit*.v`: the proof. `coq/Cel01.v` to `coq/Cel32.v`: the certificates of the 729 rectangles. `coq/Arbre8.v`: they cover everything. `coq/Boites.v`: the last square.
- [`numerics/figure_eight.py`](numerics/figure_eight.py): the ordinary computation.

```
bash coq/verify.sh          # about twenty minutes on two cores
```

## Limits

- The masses are equal, and the attraction is Newton's.
- The symmetries are those of the theorem of Chenciner and Montgomery. A dance which looks like an 8 but has fewer symmetries is not excluded, nor is one which has these symmetries and additional alignments.
- The result does not say that the figure eight minimises the action. This is another theorem, by the authors quoted above.
