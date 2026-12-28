[All the results](../../README.md) | **XXVIII. The same triangle, turned as you like** | [web page](https://dubrzr.github.io/three-body-proofs/results/28-the-same-triangle-turned-as-you-like/)

# XXVIII. The same triangle, turned as you like

**Three stars, of any weights, come from infinity, in a plane. They meet, and they go away for ever. Choose an angle, any angle. The three stars can leave with the same speeds as when they came, and with all their directions turned by the angle which you chose: as closely as you like, and without any collision.**

![Eight pictures. In each of them, three stars come from the three corners of the same dotted triangle, meet in the middle, and go to the three corners of a golden triangle: the same one, turned by the angle written in the corner of the picture.](numerics/turned.png)

*Eight motions of three stars of masses 3, 2 and 1, computed with Newton's equations. They come from the dotted triangle. They go to the golden one: the same triangle, turned by the angle which is written. The camera moves back when the stars are far apart, so that each path can be seen from one end to the other.*

## Statement

Far in the past, each star has almost a fixed velocity. These three velocities are three arrows, and their tips draw a triangle: the *triangle of arrival*. Far in the future, the new velocities draw the *triangle of departure*. These triangles can be seen in the sky. From farther and farther away, the three stars themselves draw the triangle of departure when they leave, and the triangle of arrival when they come, but upside down, since an arriving star moves towards the centre.

**Theorem.** Take any three masses. Take any triangle A: three different velocities, chosen so that the centre of mass stays at rest. Take any angle φ, and any tolerance η > 0. Then there is a motion of the three stars, in a plane, under Newton's attraction, for all the times, past and future, without any collision, and with exactly the energy of A, such that
- the triangle of arrival is A, up to η;
- the triangle of departure is A turned by the angle φ, up to η.

For φ = 0°, each star would go on straight ahead, as if it had met nobody. For φ = 180°, each star would go back to where it came from. (In the picture, the angle is the one between the two triangles in the sky: it is φ plus half a turn. Since every angle is allowed, this changes nothing.)

The triangle A may be flat: three stars on a line are allowed.

## What was known

- For two stars, everything is known since Newton. A comet which passes a star leaves with the same speed, in a direction which depends on its aim. It can be turned by any angle, except 0° and 180°.
- For three stars which draw an equilateral triangle, the theorem has been known since Lagrange (1772), and these motions are exact: each star follows a comet's path. The same is true for a few flat triangles, found by Euler (1767). These are the only triangles which can keep their shape all along. For the others, the shape must change during the meeting, and come back.
- In 2019, [Duignan, Moeckel, Montgomery and Yu](https://arxiv.org/abs/1910.05871) asked the general question: given the velocities of the past, which velocities can one have in the future? They studied the stars which stay far from one another, and which are turned only a little.
- [Maderna and Venturelli](https://arxiv.org/abs/2410.23164) write that, even for three stars in a plane, it is not known if some pairs of triangles are impossible.
- In November 2026, [Lie and Yu](https://arxiv.org/abs/2611.02781) answered for attractions stronger than Newton's (they decrease at least like 1/d³): every triangle can be reached from every triangle, in every direction. Such forces prevent the collisions in the cheapest paths. Newton's attraction does not, and their method stops there.
- Our result [XXVI](../26-any-triangle-in-almost-any-triangle-out) says that, for Newton's attraction, almost every shape can be reached from every shape. It says nothing about the direction.
- What is new here, as far as we know: for Newton's attraction and any triangle, the direction can be chosen.

## The idea of the proof

1. **The cheapest path.** Put the three stars very far away, on the triangle A. Look at all the ways to bring them to the same triangle, turned, in such a way that each side of the triangle turns by the angle φ plus half a turn. Among them, take the one whose *action* is the smallest (it is a cost which physicists add up along a path). To be sure that it exists, we add for a while a tiny extra force, stronger than gravity at very small distances. The cheapest path is then a true motion for the two forces together. Each side has to turn by more than half a turn, so the cheapest way is to come almost straight to the centre, turn there, and leave almost straight. Hence the right velocities at both ends.
2. **The three stars never come together.** Suppose that the cheapest path came too close to a triple collision. Cut it at this point. Follow the cheaper half while turning slowly, then retrace your steps, still turning. This path arrives at the right place, and it is cheaper: a contradiction. This works for every shape of triangle, and it is the heart of the proof.
3. **The extra force goes away.** When the extra force becomes weaker and weaker, two of the stars may graze each other closer and closer, one pair after the other. Again, a cheaper path decides: the two stars must come out of a near-collision almost exactly on the line by which they came in. This is just what Newton's gravity does in the limit, as Levi-Civita showed in 1920. So the path stays close to a solution of Newton's equations. If this solution has a collision, we shift it by a hair, and it passes just beside.
4. **For ever.** At both ends, the three stars are far away and move apart. They go on for ever, and their velocities have limits.

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations: the statement is in [`coq/Angle.v`](coq/Angle.v), and the words which it uses are defined in [`Triangles.v`](../26-any-triangle-in-almost-any-triangle-out/coq/Triangles.v). It uses only the four usual axioms of the real numbers in Coq. [28 altered versions](coq/TAMPERING.md) were rejected |
| Rests on | [XXVI](../26-any-triangle-in-almost-any-triangle-out): the definitions, and the aiming theorem: two encounters which send the stars exactly where one wants ([the whole picture](../../README.md#how-the-proofs-rest-on-one-another)) |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/Angle.v`](coq/Angle.v): the statement. [`coq/Final30.v`](coq/Final30.v): the theorem `any_angle`.
- The cheapest path (`Mini30` to `Minim30`): `Conc30.v` says what a cost is, `Exis30.v` and `Limite30.v` find the cheapest path as a limit of broken lines, `Euler30.v` shows that it obeys the equations of motion.
- The right velocities (`Coer30.v`, `Debut30.v`), and no triple collision (`Taille30.v`, `Triple30.v`, `Pastriple30.v`).
- Near-collisions: `Lc30.v`, `Lcb30.v` and `Retour30.v` are the variables of Levi-Civita. `Corde30.v` is the cheaper path, `Creux30.v` and `Rebond30.v` show that the two stars come out on the same line, `Rate30.v` shifts a collision by a hair, `Passage30.v` puts these pieces together, `Permut30.v` and `Permab30.v` exchange the names of the stars, and `Etapes30.v` goes from one near-collision to the next one.
- `Infini30.v`, `Toujours30.v` and `Coeur30.v`: the motion for all the times.
- [`coq/verify.sh`](coq/verify.sh) compiles everything, and prints the axioms. [`coq/TAMPERING.md`](coq/TAMPERING.md): the altered versions.
- [`numerics/turn.py`](numerics/turn.py): it solves Newton's equations from the 22 starts of `numerics/starts.json`, towards the past and towards the future, and compares the velocities with those which were wanted. [`numerics/picture.py`](numerics/picture.py): the picture above.

```
bash coq/verify.sh                  # about a quarter of an hour, needs Coq 8.18 with Coquelicot and Bignums
python3 numerics/turn.py            # a few seconds, needs numpy and scipy
```

## Limits

- "As closely as you like" is not "exactly". On the computer, the exact triangle and the exact angle seem to be reached. The theorem does not say it.
- The triangle of departure is the triangle of arrival, turned. For two triangles which do not have the same shape, result [XXIX](../29-any-triangle-in-any-triangle-out) chooses the direction too, but only for three equal stars. For other masses, this is still an open question, as far as we know.
- In our computations with the masses 3, 2 and 1, there is never a near-collision of two stars alone. When φ comes close to 180°, the triangle at the closest moment becomes small, and almost equilateral. We did not prove it.
- The motions of the theorem may contain near-collisions as close as one likes, and in this case they need a very precise aim.
