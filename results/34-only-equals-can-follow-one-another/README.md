[All the results](../../README.md) | **XXXIV. Only equals can follow one another** | [web page](https://dubrzr.github.io/three-body-proofs/results/34-only-equals-can-follow-one-another/)

# XXXIV. Only equals can follow one another

**Three stars follow the same road with the same timetable, like three trains on a line: each one passes everywhere exactly as the first one did, only later. The most famous example is the figure eight, danced by three equal stars. Can stars of different masses do it? No, never, whatever the road and whatever the delays.**

**Read the paper: [Three bodies which chase one another have equal masses](paper/follow.pdf)** (2 pages).

![On the left, three equal stars follow one another on a road shaped like an 8. On the right, the same start with one star 20 per cent heavier: the three stars leave the road, each one on its own way.](numerics/road.png)

*Left: three equal stars on the figure eight. Right: the same start, with one star 20 % heavier. The common road falls apart. The theorem says more: no other road would do either.*

## Statement

Three bodies, with any masses, attract one another as Newton says, in a plane or in space. They never collide. They follow the same closed road with the same timetable: the body i is, at the time t, where the road is at the time t + τ<sub>i</sub>. The three delays are arbitrary.

1. **They are equal.** The three masses are the same.
2. **They are evenly spaced.** Each body is exactly a third of a lap behind the next one.
3. **Other forces.** The same is true for every attraction f(r) for which f(r)/r never takes the same value at two different distances r. So it holds for all the power laws, except one: springs.
4. **With springs, it is false.** Three bodies of masses 3, 4 and 5, linked by springs, can follow one another on a circle.
5. The first statement does not speak of nothing: three equal bodies do follow one another, on Lagrange's circle, on the figure eight and on [infinitely many other roads](../22-sisters-of-the-figure-eight).

## What was known

- A motion in which bodies follow one another in this way is called a *choreography*. When the bodies are evenly spaced, Chenciner proved that the masses must be equal for at most five bodies in a plane (*Are there perverse choreographies?*, 2004). For many bodies, this is [still open](https://arxiv.org/abs/2503.08374).
- When the delays are arbitrary, Tibboel ([2020](https://arxiv.org/abs/2003.10694), J. Math. Phys. 61, 092901) wrote that nothing was known, even for three bodies. He proved that the three masses are equal if the road has an axis of symmetry.
- What is new, as far as we know: the theorem for three bodies without any condition on the road or on the delays, in a plane or in space, and its check by a proof assistant.

## The idea of the proof

1. **The film played backwards.** The centre of mass does not move, so the three positions on the road are always linked by the same equation, whose coefficients are the masses. A short computation shows that this equation stays true when the film is played backwards. This gives a rule which links three positions on the road: before, now, after.
2. **The areas.** The segment from the centre of mass to a body sweeps some area each second. The sum of these areas, weighted by the masses, never changes: this is the conservation of the angular momentum. By the rule of point 1, positions along the road behave like a wave with a certain frequency. An area is a product of two such waves, so it can only contain twice this frequency, or none. But the conservation law asks for the frequency itself. The two agree only when the frequency is a third of a turn, and this means that the masses are equal. Otherwise, each area is constant.
3. **Then the force on each body always points to the centre of mass.** For three bodies, this happens only if they are aligned or if they form an equilateral triangle. And they cannot go from one shape to the other.
4. **Always equilateral?** Then the distances to the centre of mass are in a fixed ratio, given by the masses. But the three bodies follow the same road, so the largest distance is the same for all three. So the ratio is 1, and the masses are equal.
5. **Always aligned?** Either their line turns, and then the three bodies are at the same distance from the centre of mass, which is impossible for three different points of a line. Or the line does not turn, and then the body at one end is always pulled to the same side, so it can never come back.

No computer calculation is needed in this proof.

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from the equations of motion: the statements and all the definitions are in [`coq/Follow.v`](coq/Follow.v). It uses only the four usual axioms of the real numbers in Coq. Twenty-nine [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | no other result of this repository ([the whole picture](../../README.md#how-the-proofs-rest-on-one-another)) |
| Second check | a [search by computer](numerics/follow.py) among closed roads, for the masses 1, 1 and M. The best road breaks Newton's law by 6 % for M = 0.8, 1.4 % for M = 0.95, 0.28 % for M = 0.99 and 0 for M = 1 |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`paper/follow.pdf`](paper/follow.pdf): the theorem, its proof and three remarks.
- [`coq/Follow.v`](coq/Follow.v): the definitions and the four statements. It fits on two pages.
- [`coq/Equals.v`](coq/Equals.v): the theorems `only_equals` and `every_attraction`. [`coq/Springs.v`](coq/Springs.v): the masses 3, 4 and 5 with springs. [`coq/Circle.v`](coq/Circle.v): Lagrange's circle.
- `coq/Renverse.v`: point 1 above. `coq/Suivre.v`: points 2 to 5.
- [`numerics/follow.py`](numerics/follow.py): the figure eight, the same start with a heavier star, and the search. [`numerics/picture.py`](numerics/picture.py): the picture above.

```
bash coq/verify.sh             # about twenty seconds
python3 numerics/follow.py     # about ten seconds, needs numpy and scipy
```

## Limits

- Three bodies only. For many bodies the question is open, even on a circle.
- All three bodies have to follow the road. If only two of them do, and the third one goes its own way, nothing is said about the two masses.
- The road is closed, and there is no collision.
