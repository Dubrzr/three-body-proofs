[All the results](../../README.md) | **XXXII. The exact mirror** | [web page](https://dubrzr.github.io/three-body-proofs/results/32-the-exact-mirror/)

# XXXII. The exact mirror

**Three stars with any masses come from infinity, in a plane, from the three corners of a triangle. They can go away for ever to the three corners of its image in a mirror. The image is exact, and the whole motion is its own image: what happens after is the reflection of what happened before.**

![Eight pictures. In each of them, three stars of different sizes come from the three corners of a dotted triangle, meet in the middle, and go to the three corners of a golden triangle. A thin green line goes through the middle: it is the mirror. The golden triangle is the exact image of the dotted one, and the bright half of each path is the exact image of its pale half.](numerics/exact.png)

*Eight motions, computed with Newton's equations. Above, the masses are 3 (red), 2 (blue) and 1 (yellow); below, 1, 4 and 1. The stars come from the dotted triangle along the pale paths, and go to the golden triangle along the bright paths. The green line is the mirror: at the same instant, the three stars cross it at right angles. The camera moves back when the stars are far apart, so that each path can be seen from one end to the other.*

## Statement

Far in the past, each star has almost a fixed velocity. These three velocities are three arrows, and their tips draw a triangle: the *triangle of arrival*. Far in the future, the new velocities draw the *triangle of departure*. The energy never changes, so the two triangles always have the same energy.

**Theorem (the exact mirror).** Take three stars with any masses, and any triangle A (three different velocities, chosen so that the centre of mass stays at rest). Take any mirror, that is any straight line through the centre, and any tolerance η > 0. Then there are a triangle A', which is equal to A up to η and has the same energy, and a motion of the three stars, in a plane, under Newton's attraction, for all the times, past and future, without any collision, such that
- the triangle of arrival is exactly A';
- the triangle of departure is exactly the image of A' in the mirror;
- the motion is symmetric: at the time −t, each star is exactly at the image of its own place at the time t, in the line L which goes through the centre, at right angles to the mirror.

So at the time 0 the three stars are in line, on L. The word "exactly" is the point: only the choice of the triangle has a tolerance.

The picture shows the stars, not their velocities. The dotted triangle is A' upside down, since an arriving star moves towards the centre. So the mirror of the picture is the line L.

## What was known

- In 2019, [Duignan, Moeckel, Montgomery and Yu](https://arxiv.org/abs/1910.05871) asked the general question: given the velocities of the past, which velocities can one have in the future?
- In 2026, [Moeckel](https://arxiv.org/abs/2602.17506) studied the triangles with two equal sides which keep an axis of symmetry during the whole motion. [Lie and Yu](https://arxiv.org/abs/2611.02781) answered the general question for attractions stronger than Newton's.
- In October 2026, [Chen and Yu](https://arxiv.org/abs/2610.22849) used the same idea as here (half of a motion, which starts at right angles to a line, and its reflection) for a small body which has no mass, and which moves among heavy bodies whose motion is given. Here the three bodies attract each other, and the new difficulty is that the three of them could start from the same point.
- Our result [XXXI](../31-through-the-mirror) says that three *equal* stars can go from A to its image, up to η. Here the masses are any three masses, and the image is exact.
- What is new here, as far as we know: this theorem, for three stars which attract each other.

## The idea of the proof

1. **Half of the motion is enough.** Suppose that at the time 0 the three stars are on the line L, and that they move at right angles to L. Then, in Newton's equations, the past is the image of the future in L. So we only have to choose the future.
2. **The cheapest path, from the wrong side.** Among all the paths which start anywhere on the line and which end, very far away, in the wanted directions, we take the cheapest. In the end, two of the stars must go to one side and the third one to the other side. We ask the third star to start on the wrong side of the two others. Without this rule, it would always be cheaper to start farther and farther away. Since the start may slide along the line, the cheapest path leaves the line at right angles.
3. **The three stars do not start from the same point.** This is the hard part. Suppose that they do. An [equation of Montgomery](https://arxiv.org/abs/math/0601269) for the area of the triangle shows that, at some instants as close to the start as one likes, the triangle is almost equilateral. Then there is a cheaper path. It moves only one of the three stars, so one side of the triangle does not change, and the two others become cheaper, whatever the masses. This detour is a broken line, found by the computer. Coq checks, with whole numbers only, that it is cheaper for all the angles.
4. **Two stars which start very close.** If the two stars are allowed to exchange their places, the near-collision is not the cheapest start. If one of them is the star which is on the wrong side, we do not follow the cheapest path near its start: we follow a true motion, which leaves the line at right angles with the two stars at a very small distance, and which soon has almost the same places and velocities. Its past is the image of its future, so it is a motion without any collision.
5. **For ever.** This motion goes on for ever, and its velocities tend to a triangle as close as we like to the one which was wanted. A small change of scale gives exactly the energy of A. If A is flat, or if one of its corners is on the mirror, we first move A by less than the tolerance.

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations: the statement is in [`coq/ExactMirror.v`](coq/ExactMirror.v), and the words which it uses are defined in [`Triangles.v`](../26-any-triangle-in-almost-any-triangle-out/coq/Triangles.v). It uses only the four usual axioms of the real numbers in Coq. 33 altered versions were [rejected](coq/TAMPERING.md) |
| Rests on | [XXVIII](../28-the-same-triangle-turned-as-you-like): the cheapest path between two places and its near-collisions. What is new is the start, which is free on a line, and the proof that the three stars do not start from the same point ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/ExactMirror.v`](coq/ExactMirror.v): the statement. [`coq/Exact35.v`](coq/Exact35.v): the theorem `exact_mirror`, and the special triangles.
- No triple collision at the start: `Aire35.v` (the equation of Montgomery), `Equi35.v`, `Forme35.v` and `Quasi35.v` (the triangle is almost equilateral), `Detour35.v` and `Detreel35.v` (the detour, checked with whole numbers), `Bas35.v`, `Piece35.v`, `Pres35.v`, `Concu35.v`, `Total35.v` and `Triple35.v` (the prices), `Fini35.v` (the conclusion).
- The cheapest path: `Petit35.v`, `Depmin35.v` and `Essai35.v` (it exists), `Var35.v` (it leaves the line at right angles), `Calib35.v` (its velocities, far away), `Loin35.v`, `Paires35.v`, `Gros35.v`, `Suivi35.v` and `Sanstriple35.v` (it stays away from the collisions).
- Two stars very close at the start: `Cible35.v`, `Eject35.v`, `Symdep35.v`, `Suitsym35.v`. The whole motion: `Coeur35.v`. Any mirror, any star on the wrong side: `Mots35.v`, `Fin35.v`, `Hors35.v`.
- The tools of result [XXVIII](../28-the-same-triangle-turned-as-you-like) are used too.
- [`coq/verify.sh`](coq/verify.sh) compiles everything, and prints the axioms. [`coq/TAMPERING.md`](coq/TAMPERING.md): the altered versions.
- [`numerics/exact_mirror.py`](numerics/exact_mirror.py): it solves Newton's equations from the starts of `numerics/starts.json`, towards the past and towards the future, and compares the departure with the image of the arrival. [`numerics/picture.py`](numerics/picture.py): the picture above.

```
bash coq/verify.sh                  # about twenty minutes, needs Coq 8.18 with Coquelicot and Bignums
python3 numerics/exact_mirror.py    # a few seconds, needs numpy and scipy
```

## Limits

- The triangle of arrival is A', as close to A as one likes. The theorem does not say that it can be exactly A. On paper, we think that A itself is possible, except perhaps for some exceptional triangles, for which two stars would bounce on each other at the time 0. This part has not been checked by Coq.
- The theorem gives one motion for each mirror. It does not say how many there are. On the computer, we often find several of them.
- When two stars start very close to each other, the motion needs a very precise aim.
- Only triangles which are the image of each other: for two different triangles and three different masses, the question is still open.
