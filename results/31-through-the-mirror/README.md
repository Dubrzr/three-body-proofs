[All the results](../../README.md) | **XXXI. Through the mirror** | [web page](https://dubrzr.github.io/three-body-proofs/results/31-through-the-mirror/)

# XXXI. Through the mirror

**Three equal stars come from infinity, in a plane, from the three corners of a triangle. They can go away for ever to the three corners of its image in a mirror, each star to the image of its own corner. You choose the triangle, and you choose the direction of the mirror.**

![Eight pictures. In each of them, three stars come from the three corners of the same dotted triangle, meet in the middle, and go to the three corners of a golden triangle. A thin straight line goes through the middle: it is the mirror, and the golden triangle is the image of the dotted one. The mirror is turned a little more in each picture.](numerics/mirror.png)

*Eight motions of three equal stars, computed with Newton's equations. They come from the dotted triangle, which is the same in the eight pictures. The thin line is the mirror. They go to the golden triangle, which is the image of the dotted one. The camera moves back when the stars are far apart, so that each path can be seen from one end to the other.*

## Statement

Far in the past, each star has almost a fixed velocity. These three velocities are three arrows, and their tips draw a triangle: the *triangle of arrival*. Far in the future, the new velocities draw the *triangle of departure*. The energy never changes, so the two triangles always have the same energy.

Each star has a name. If one goes from the star 0 to the star 1, then to the star 2, one turns clockwise or counterclockwise around the triangle. When the two triangles turn in the same sense, our result [XXIX](../29-any-triangle-in-any-triangle-out) says that everything is possible. Here they turn in opposite senses. A mirror does exactly this: in a mirror, a clock turns backwards.

**Theorem 1 (the mirror).** Take three stars of the same mass, and any triangle A (three different velocities, chosen so that the centre of mass stays at rest). Take any mirror, and any tolerance η > 0. Then there is a motion of the three stars, in a plane, under Newton's attraction, for all the times, past and future, without any collision, and with exactly the energy of A, such that
- the triangle of arrival is A, up to η;
- the triangle of departure is the image of A in the mirror, up to η.

The picture shows the stars, not their velocities. The dotted triangle is A upside down, since an arriving star moves towards the centre. So the mirror of the picture is at right angles to the mirror of the velocities.

**Theorem 2 (crossed triangles).** Take two triangles A and B with the same energy. Take two of the stars, i and j. Draw two "crossed" triangles. The first one has the corner i of A and the corner j of B. The second one has the corner j of A and the corner i of B. (The third corner is the only one which leaves the centre of mass at rest.) If both have less energy than A and B, then the three stars can go from A to B, up to η, without any collision.

**Theorem 3 (most pairs).** There is a weaker condition, which is a little longer to write: it is called `good_pair` in [`coq/Mirror.v`](coq/Mirror.v). A computer checks it for a given pair in a moment. We drew 800,000 pairs of triangles of opposite senses at random (Gaussian velocities, then both triangles are brought to the same energy): 34.6% of them satisfy the condition of Theorem 2, and 97.3% satisfy this one. For all these pairs, the three stars can go from A to B, up to η.

With result XXIX, this settles all the pairs of the same sense, and about 97 pairs out of 100 when the senses are opposite.

## What was known

- In 2019, [Duignan, Moeckel, Montgomery and Yu](https://arxiv.org/abs/1910.05871) asked the general question: given the velocities of the past, which velocities can one have in the future?
- In 2026, [Moeckel](https://arxiv.org/abs/2602.17506) studied the triangles with two equal sides which keep an axis of symmetry during the whole motion. [Lie and Yu](https://arxiv.org/abs/2611.02781) answered the general question for attractions stronger than Newton's.
- Our result [XXIX](../29-any-triangle-in-any-triangle-out) answers it for three equal stars under Newton's attraction, when the two triangles go round in the same sense. For opposite senses, it could only say something if nobody can tell the three stars apart.
- What is new here, as far as we know: three equal stars which have names, and two triangles which go round in opposite senses.

## The idea of the proof

1. **The cheapest path.** As in result XXIX, we look at all the ways to bring the three stars from A to B, we sort them into sixteen kinds, and we take the cheapest path of one kind. The kind must be well chosen: if it contains a short cut, the cheapest path takes it, and the velocities at both ends are wrong.
2. **Two gates.** With the differences between A and B, we draw three half-lines, one for each star (it concerns the two other stars): they are the gates. For a good kind, every path must go through the gate of the star i and through the gate of the star j, in one order or in the other. Between the two gates, the best that a path can do is to move with the velocities of a crossed triangle. If the crossed triangles have less energy than A, this does not save anything, and the cheapest path is not a short cut.
3. **The mirror.** Measure the distance from the tip of each velocity to the line of the mirror, with a sign for each side. When A is crossed with its image, the energy of the crossed triangle is smaller than the energy of A by exactly 2·M·y·y', where M is the mass of a star, and y and y' are the distances of the two chosen stars. The three distances add up to zero, since the centre of mass is at rest. So two of the three stars are always on the same side of the mirror. For these two stars, y·y' is positive, and Theorem 2 applies. (If a star is exactly on the line, we first move the mirror by less than the tolerance.)
4. **The three stars never come together.** Suppose that the cheapest path came too close to a triple collision. We replace this part by a detour, during which the small triangle turns over. Here is the difficulty which had stopped us in result XXIX: for some directions, this detour is more expensive than the way through the collision. But the kinds go by pairs. When a kind is good, its *opposite* is good too, and the directions of the two detours differ by half a turn of a dial. One of the two is always cheaper than the collision. We take the cheaper of the two paths. The detours are ten broken lines, found by the computer. Coq checks, with whole numbers only, that together they cover all the angles.
5. **The end of the proof** is the one of result XXIX: the extra force which helped us goes away, near-collisions of two stars are avoided by a hair, and the special cases are avoided by a tiny move.

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations: the three statements are in [`coq/Mirror.v`](coq/Mirror.v), and the words which they use are defined in [`Triangles.v`](../26-any-triangle-in-almost-any-triangle-out/coq/Triangles.v) and [`Angle.v`](../28-the-same-triangle-turned-as-you-like/coq/Angle.v). They use only the four usual axioms of the real numbers in Coq. 31 altered versions were [rejected](coq/TAMPERING.md). The percentages of Theorem 3 come from a program, not from Coq |
| Rests on | [XXIX](../29-any-triangle-in-any-triangle-out): the whole method, and the sixteen kinds of paths. What changes is the kind which one takes, and the detours around a triple collision, where the triangle must turn over ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/Mirror.v`](coq/Mirror.v): the statements. [`coq/Miroir33.v`](coq/Miroir33.v): the theorems `mirror_image` and `crossed_triangles`. [`coq/Plupart33.v`](coq/Plupart33.v): the theorem `good_pairs`.
- The gates: `Echange33.v` (two gates), `Mots33.v` and `Trois33.v` (three gates), `Paires33.v` and `Classes33.v` (which kind to take).
- No triple collision: `Data33.v` contains the ten detours. `Lagr33.v` checks them with whole numbers, `Angle33.v` covers all the angles, `Choc33.v`, `Face33.v` and `Comp33.v` put the descent, the detour and the ascent together, and `Niveau33.v` concludes.
- The cheapest path and its two ends: `Milieu33.v`, `Debut33.v`, `Coeur33.v`. The special cases: `Strict33.v`, `Ouvert33.v`, `Toutes33.v`.
- The tools of results [XXVIII](../28-the-same-triangle-turned-as-you-like) and [XXIX](../29-any-triangle-in-any-triangle-out) are used too.
- [`coq/verify.sh`](coq/verify.sh) compiles everything, and prints the axioms. [`coq/TAMPERING.md`](coq/TAMPERING.md): the altered versions.
- [`numerics/mirror.py`](numerics/mirror.py): it solves Newton's equations from the starts of `numerics/starts.json`, towards the past and towards the future, and compares the velocities with those which were wanted. [`numerics/picture.py`](numerics/picture.py): the picture above. [`numerics/good_pairs.c`](numerics/good_pairs.c): the percentages of Theorem 3.

```
bash coq/verify.sh                  # about twenty-five minutes, needs Coq 8.18 with Coquelicot and Bignums
python3 numerics/mirror.py          # a few seconds, needs numpy and scipy
gcc -O2 numerics/good_pairs.c -lm -o good_pairs && ./good_pairs 400000 7
```

## Limits

- "As closely as you like" is not "exactly". On the computer, the image is exact, and we see why: in the eight motions of the picture, there is a moment when the three stars are aligned on the thin line, and they all cross it at right angles. So the future is the image of the past. The theorem does not say it, but our result [XXXII](../32-the-exact-mirror) proves it: there, the image is exact.
- Three equal masses only. For the mirror (Theorem 1), result [XXXII](../32-the-exact-mirror) treats any three masses.
- About 3 pairs of opposite senses out of 100 are not covered by Theorem 3. For most of them, a finer study of the angles could perhaps conclude. But for a few of them (about 4 in 10,000, on the computer), in all the good kinds, the cheapest path seems to go straight through the triple collision. Then this method cannot work, and we do not know if the three stars can go from A to B.
- The motions of the theorem may contain near-collisions as close as one likes, and in this case they need a very precise aim.
