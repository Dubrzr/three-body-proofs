[All the results](../../README.md) | **XXIX. Any triangle in, any triangle out** | [web page](https://dubrzr.github.io/three-body-proofs/results/29-any-triangle-in-any-triangle-out/)

# XXIX. Any triangle in, any triangle out

**Three equal stars come from infinity, in a plane. They meet, and they go away for ever. You choose the three velocities with which they come. You also choose the three velocities with which they will leave. If the energy is the same, and if the two triangles of velocities go round in the same sense, then there is such a meeting: as closely as you like, and without any collision.**

**Read the paper: [Scattering of three equal masses: shape and direction](paper/anypair.pdf)** (3 pages).

![Eight pictures. In each of them, three stars come from the three corners of the same dotted triangle, meet in the middle, and go to the three corners of a golden triangle, which is different each time: equilateral, right-angled, very thin, flat.](numerics/pairs.png)

*Eight motions of three equal stars, computed with Newton's equations. They come from the dotted triangle, which is the same in the eight pictures. They go to the golden one. The camera moves back when the stars are far apart, so that each path can be seen from one end to the other.*

## Statement

Far in the past, each star has almost a fixed velocity. These three velocities are three arrows, and their tips draw a triangle: the *triangle of arrival*. Far in the future, the new velocities draw the *triangle of departure*. These triangles can be seen in the sky. From farther and farther away, the three stars themselves draw the triangle of departure when they leave, and the triangle of arrival when they come, but upside down, since an arriving star moves towards the centre.

The energy of a motion never changes. So the two triangles always have the same energy, and this must be asked.

**Theorem 1.** Take three stars of the same mass. Take any two triangles A and B with the same energy (three different velocities, chosen so that the centre of mass stays at rest). Suppose that they go round in the same sense: from the star 0 to the star 1, then to the star 2, one turns counterclockwise in both of them, or clockwise in both of them. Take any tolerance η > 0. Then there is a motion of the three stars, in a plane, under Newton's attraction, for all the times, past and future, without any collision, and with exactly the energy of A and B, such that
- the triangle of arrival is A, up to η;
- the triangle of departure is B, up to η.

Both the shape and the direction of B are free. The triangles may be flat (three stars on a line), and a flat triangle goes with every other triangle.

**Theorem 2.** Suppose that nobody can tell the three stars apart: one only sees three points in the sky. Then the sense does not matter: the three stars can go from any triangle to any triangle of the same energy. (If A and B go round in opposite senses, the stars 1 and 2 exchange their corners in B.)

## What was known

- For two stars, everything is known since Newton. A comet which passes a star leaves with the same speed, in a direction which depends on its aim.
- In 2019, [Duignan, Moeckel, Montgomery and Yu](https://arxiv.org/abs/1910.05871) asked the general question: given the velocities of the past, which velocities can one have in the future? They studied the stars which stay far from one another, and which are turned only a little.
- [Maderna and Venturelli](https://arxiv.org/abs/2410.23164) write that, even for three stars in a plane, it is not known if some pairs of triangles are impossible.
- In November 2026, [Lie and Yu](https://arxiv.org/abs/2611.02781) answered for attractions stronger than Newton's (they decrease at least like 1/d³): every triangle can be reached from every triangle. Such forces prevent the collisions in the cheapest paths. Newton's attraction does not, and their method stops there.
- Our result [XXVI](../26-any-triangle-in-almost-any-triangle-out) says that, for Newton's attraction and any three masses, almost every shape can be reached from every shape. It says nothing about the direction. Our result [XXVIII](../28-the-same-triangle-turned-as-you-like) chooses the direction, but the shape must stay the same.
- What is new here, as far as we know: for Newton's attraction and three equal stars, the shape and the direction can be chosen together.

## The idea of the proof

1. **The cheapest path.** Put the three stars very far away, on the triangle A. Look at the ways to bring them to the triangle B. Among them, take the one whose *action* is the smallest (it is a cost which physicists add up along a path). To be sure that it exists, we add for a while a tiny extra force, stronger than gravity at very small distances. The cheapest path is then a true motion.
2. **Sixteen kinds of paths.** The three stars can go from A to B in many ways: each pair can turn around itself in one sense or in the other. We sort all the paths into sixteen kinds, and we take the cheapest path of one kind. Not every kind is good. If a kind contains a short cut, the cheapest path takes it, and the velocities at both ends are wrong.
3. **A gate which every path must go through.** At the beginning, the three stars come with the velocities A. At the end, they leave with the velocities B. With the differences between A and B, we draw three half-lines, one for each pair of stars. We show that, for two well-chosen kinds among the sixteen, a path which stays in the useful region must cross one of these half-lines, then another one, then the first one again. In all cases, when we add up the costs, the path is at least as expensive as the one which comes straight to the centre and leaves straight from it. So the cheapest path must do almost the same, and it has the right velocities at both ends.
4. **The three stars never come together.** Suppose that the cheapest path came too close to a triple collision. We replace this part: the stars go down to a small equilateral triangle, make a detour around the collision, and go up again. For the two kinds which we have chosen, this is always cheaper, whatever the directions are: a contradiction. The detours are six broken lines, found by the computer. Coq checks, with whole numbers only, that together they cover all the angles, and that each of them is cheaper than the way through the collision, by 5 parts in 10,000 at least.
5. **The extra force goes away.** When the extra force becomes weaker and weaker, two of the stars may graze each other closer and closer. As in result XXVIII, the path stays close to a solution of Newton's equations, and a possible collision is avoided by a hair. At both ends, the three stars are far away, and they go on for ever.
6. **The special cases.** If A or B is flat, or if some lines happen to be parallel, we move the triangles by less than the tolerance.

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations: the two statements are in [`coq/AnyPair.v`](coq/AnyPair.v), and the words which they use are defined in [`Triangles.v`](../26-any-triangle-in-almost-any-triangle-out/coq/Triangles.v) and [`Angle.v`](../28-the-same-triangle-turned-as-you-like/coq/Angle.v). They use only the four usual axioms of the real numbers in Coq. 30 altered versions were [rejected](coq/TAMPERING.md) |
| Rests on | [XXVIII](../28-the-same-triangle-turned-as-you-like): the whole method: the cheapest path, its near-collisions, the motion for all the times. What changes is the kind of paths among which one looks for the cheapest ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/AnyPair.v`](coq/AnyPair.v): the statements. [`coq/Final31.v`](coq/Final31.v): the theorems `any_pair` and `identical_stars`.
- The sixteen kinds of paths: `Spin31.v` lifts each triangle to a pair of complex numbers, in sixteen ways. `Coupe31.v`, `Deck31.v`, `Traverse31.v`, `Topo31.v` and `Classe31.v` are the gate, `Calib31.v`, `Evene31.v`, `Suite31.v` and `Debut31.v` give the velocities at both ends.
- No triple collision: `Data31.v` contains the six detours. `Cert31.v` checks them with whole numbers, `Lagr31.v` and `Angle31.v` cover all the angles, `Comp31.v` puts the descent, the detour and the ascent together, and `Niveau31.v` concludes.
- The cheapest path of one kind (`Exis31.v`, `Euler31.v`, `Limite31.v`, `Minim31.v`), and its near-collisions (`Cordes31.v` to `Etapes31.v`). These files follow those of result [XXVIII](../28-the-same-triangle-turned-as-you-like), whose tools are used too.
- `Generic31.v` and `Strict31.v`: the special cases. `Coeur31.v`: the motion for all the times.
- [`coq/verify.sh`](coq/verify.sh) compiles everything, and prints the axioms. [`coq/TAMPERING.md`](coq/TAMPERING.md): the altered versions.
- [`numerics/pairs.py`](numerics/pairs.py): it solves Newton's equations from the starts of `numerics/starts.json`, towards the past and towards the future, and compares the velocities with those which were wanted. [`numerics/picture.py`](numerics/picture.py): the picture above.

```
bash coq/verify.sh                  # about twenty-five minutes, needs Coq 8.18 with Coquelicot and Bignums
python3 numerics/pairs.py           # a few seconds, needs numpy and scipy
```

## Limits

- "As closely as you like" is not "exactly". On the computer, the exact triangles seem to be reached. The theorem does not say it. The triangle of arrival is also drawn up to η: the theorem does not say what can be reached from a triangle A which is fixed exactly.
- Three equal masses only. For other masses, the gate and the detours around the triple collision have to be studied again, and we have not done it.
- Three stars which have names, and two triangles which go round in opposite senses: this theorem says nothing about them. Our result [XXXI](../31-through-the-mirror) settles most of these pairs, and all those where B is the image of A in a mirror.
- The motions of the theorem may contain near-collisions as close as one likes, and in this case they need a very precise aim.
