# Three bodies, one AI, thirty-eight results

**English** | [Français](README.fr.md)

[![Three bodies on their orbit, and the sequence of numbers that they write](page/preview.jpg)](https://dubrzr.github.io/three-body-proofs/en/)

**Three bodies of equal mass attract each other. Does every dance that one can imagine really exist?** The mathematician Richard Montgomery has been asking this for more than twenty years. This repository holds thirty-eight results on this question and its neighbours, with their proofs. These proofs were found by an AI, Claude, in December 2026.

| You are curious | You are a mathematician |
|---|---|
| [Films without formulas](https://dubrzr.github.io/three-body-proofs/en/), and [a simulation to touch](https://dubrzr.github.io/three-body-proofs/three-body-problem-simulation/) | [The paper, 6 pages](results/10-every-family/paper/paper.pdf) |
| [The thirty-eight results](#the-results), one sentence each | [The statement in Coq](results/10-every-family/coq/AllFamilies.v), with every definition |
| [What is sure, and what is not](#before-you-believe-it) | [The folder of the main result](results/10-every-family) |
| [Is the three-body problem solved?](https://dubrzr.github.io/three-body-proofs/is-the-three-body-problem-solved/) | [Report an error](https://github.com/Dubrzr/three-body-proofs/issues) |

## Short papers, made to be read

Each of these papers can be read without opening the code. It says what is proved, what was known before and from whom, how the proof works, what the proof assistant checks, and what is not proved. When there is a computation, it gives the numbers which a specialist can compute again. No specialist has reviewed these papers yet.

| Paper | Pages | In one sentence |
|---|---|---|
| [Every free homotopy class of the planar three-body problem with equal masses is realized at zero angular momentum](results/10-every-family/paper/paper.pdf) | 6 | For three equal masses, every dance exists. |
| [Answers to seven questions on brake orbits](results/15-seven-questions/paper/seven-questions.pdf) | 7 | One answer to each of the seven questions of Hristov, Hristova, Montgomery and Trettel (December 2026), at least for some masses. |
| [There is only one figure eight](results/18-only-one-figure-eight/paper/only-one-figure-eight.pdf) | 5 | For each period, exactly one, with its symmetries and no extra alignment. |
| [The figure eight has infinitely many sisters](results/22-sisters-of-the-figure-eight/paper/sisters-of-the-figure-eight.pdf) | 3 | Infinitely many choreographies without any rotation, of infinitely many types. |
| [Every braid on three strands is drawn by a periodic solution of the three-body problem with equal masses](results/11-every-braid/paper/braids.pdf) | 4 | Three equal stars can draw any braid, and come back exactly. |
| [Brake orbits of three equal masses realizing every reduced syzygy word](results/12-from-rest-to-rest/paper/brake.pdf) | 4 | From one rest to the next, every dance exists too. |
| [Three equal masses with zero angular momentum: no letter can be omitted](results/01-nobody-is-forgotten/paper/paper.pdf) | 3 | Each of three equal stars passes between the two others again and again. |
| [Three bodies which chase one another have equal masses](results/34-only-equals-can-follow-one-another/paper/follow.pdf) | 2 | Whatever the road, and whatever the delays. |
| [Every bounded solution crosses its virial hypersurface](results/24-a-group-must-breathe/paper/crossing.pdf) | 1 | A proof in three lines, for any number of bodies. |

[Every result on its own page](https://dubrzr.github.io/three-body-proofs/results/)

## The results

When three bodies are on a line, one of them is in the middle. Write down its number each time and you get a sequence: 3, 1, 2, 3, 2… Almost everything below is about these sequences, for three equal masses without overall rotation (zero angular momentum).

| | In one sentence | Checked by | Level |
|---|---|---|---|
| [X](results/10-every-family) | **Every dance exists.** Compose a sequence, three bodies can dance it. | Coq | 5 |
| [III](results/03-a-refuted-conjecture) | **A dance that was thought impossible.** Its list of alignments reduces to 2, 3, 2, 3 and so on. It was conjectured that no motion does this. One does. | Coq | 4 |
| [VI](results/06-any-list-of-numbers) | **Reciting any number.** Dictate any list of numbers, a motion recites it. | Coq | 4 |
| [VII](results/07-ever-farther-and-back) | **Going ever farther, and always coming back.** A star can leave farther and farther, without any limit, and come back each time. | validated numerics | 4 |
| [XI](results/11-every-braid) | **Every braid exists.** In space-time, three bodies can draw any braid with three strands, and come back exactly. | Coq | 4 |
| [XXXVII](results/37-a-trio-that-never-separates) | **The trio that never separates.** Three stars of masses 8, 12 and 15 are released from rest. For a whole region of starting places, with a non-zero area, nobody ever leaves and nobody ever collides. For these masses, it answers the fourth of the seven questions asked on 18 December 2026. | Coq | 4 |
| [XXXVI](results/36-every-dance-with-different-masses) | **Every dance, even with a lighter star.** Result X is not a privilege of equal stars. When the third star is half as heavy as the two others, every dance is still possible, without overall rotation. It is also true for three stars of three different masses, when they are close enough to 1, 1 and 1/2. | Coq | 4 |
| [XXVI](results/26-any-triangle-in-almost-any-triangle-out) | **Any triangle in, almost any triangle out.** Three stars, of any masses, come from infinity, in a plane, drawing any triangle. They can leave drawing almost any other triangle: they graze one another, two by two. Two encounters are enough when the masses are comparable. When one star is light, it plays ping-pong between the two others. It answers a question of 2020, and the main part of another one. | Coq | 5 |
| [XXIX](results/29-any-triangle-in-any-triangle-out) | **Any triangle in, any triangle out.** Three equal stars come from infinity, in a plane, drawing any triangle. Choose another one, with the same energy: any shape, any direction. They can leave drawing it, as closely as one likes, if the two triangles go round in the same sense. And if nobody can tell the three stars apart, no triangle at all is out of reach. Until now, this was known only for forces stronger than Newton's. | Coq | 5 |
| [XXXII](results/32-the-exact-mirror) | **The exact mirror.** Three stars with any masses come from infinity, in a plane, from the three corners of a triangle: any triangle, up to an error as small as one likes. They can go away for ever to the three corners of its image in any mirror, and this image is exact. The whole motion is symmetric: what happens after is the reflection of what happened before. | Coq | 4 |
| [XXXI](results/31-through-the-mirror) | **Through the mirror.** Three equal stars come from infinity, in a plane, from the three corners of any triangle. They can go away for ever to the three corners of its image in a mirror, as closely as one likes, and the mirror can be turned as one likes. More generally, when two triangles go round in opposite senses, the stars can go from the first one to the second one about 97 times out of 100. | Coq | 4 |
| [XXVIII](results/28-the-same-triangle-turned-as-you-like) | **The same triangle, turned as you like.** Three stars, of any masses, come from infinity, in a plane, drawing any triangle. Choose an angle, any angle. They can leave drawing the same triangle, turned by this angle, as closely as one likes. Until now, for any triangle, this was known only for forces stronger than Newton's. | Coq | 4 |
| [XXVII](results/27-three-stars-count-the-digits-of-pi) | **Three stars count the digits of π.** A light star goes back and forth between two big ones. The greatest number of crossings during their meeting is 3, 31, 314, 3141... according to its weight. Behind this game there is a law, for any number of stars: during a meeting, the shape of the group changes by less than half a turn. | Coq | 4 |
| [XVIII](results/18-only-one-figure-eight) | **There is only one figure eight.** The famous dance on a curve shaped like an 8, proved to exist in 2000, is unique: for each period, there is exactly one. | Coq | 4 |
| [XXII](results/22-sisters-of-the-figure-eight) | **The figure eight has infinitely many sisters.** Three equal stars can follow one another for ever on one closed curve, while the trio as a whole does not spin at all. The figure eight is one of these dances. There are infinitely many others, with every list of alignments of odd length. | Coq | 4 |
| [XXX](results/30-the-beginning-the-dance-and-the-end) | **You choose the whole story.** A star comes from very far and meets two others. The three of them dance, then one leaves for ever. For three equal stars which do not spin as a whole, the star that comes, the dance and the star that leaves can all be chosen in advance. You can also decide that nobody ever leaves. | Coq | 4 |
| [XXXV](results/35-every-dance-at-a-safe-distance) | **Every dance, without ever grazing.** Three equal stars can dance every dance without ever grazing one another and without ever stopping: a smallest distance, a largest distance and a smallest speed are fixed beforehand, the same for all the dances. For three equal stars without overall rotation, this answers a question asked by Montgomery in 2026. | Coq | 3 |
| [XIII](results/13-the-ending) | **An ending that cannot be guessed.** However close one looks, each of the three bodies can be the one that is expelled. | Coq | 4 |
| [XXV](results/25-any-shape-in-any-shape-out) | **Any shape in, any shape out.** Three stars come from infinity drawing a triangle, meet, and go away for ever drawing another one. Choose the two triangles: if they have two equal sides, and if the third star is not heavier than its two twin companions, there is always a way to aim. | Coq | 4 |
| [XXXIV](results/34-only-equals-can-follow-one-another) | **Only equals can follow one another.** Three stars follow the same road with the same timetable, like three trains on a line: each one passes everywhere exactly as the first one did, only later. Then they have the same mass, whatever the road and whatever the delays, and each one is a third of a lap behind the next. For three stars it was known only for roads which have an axis of symmetry, or for equal delays. | Coq | 3 |
| [XXIII](results/23-a-visitor-that-leaves-no-trace) | **A visitor that leaves no trace.** Two twin stars turn on a perfect circle, and a third one dives through the middle. Can it go away and leave them on exactly the same circle? If it passes twice, yes, for well-chosen masses. If it passes only once, never. It answers a question asked in March 2026. | Coq | 3 |
| [XXXIII](results/33-the-grip-must-loosen) | **The grip must loosen.** Two twin stars turn on a perfect circle. A visitor passes through the middle, and in the end it leaves them on the same circle. Can the three stars stay, at every instant, at least as tightly packed as the twins were alone? Never, whatever the masses. But they can come as close to it as one likes, with a light and slow visitor. It answers the second part of the question of result XXIII. | Coq | 3 |
| [XXI](results/21-even-laplaces-demon) | **Even Laplace's demon cannot tell.** Will one of three equal stars leave for ever? No method can answer in every case, not even a machine which computes with all the digits and can watch the exact motion at any time. | Coq | 3 |
| [XX](results/20-any-past-any-future) | **Any past, any future.** When three equal stars cannot all fly apart, four fates are possible, and the same four pasts. In space, all the sixteen histories exist. | Coq | 3 |
| [XV](results/15-seven-questions) | **A dance that holds.** Three stars of masses 8, 12 and 15, dropped without velocity, come back to rest for ever, without collision, and to first order no small disturbance grows exponentially. It answers one of seven questions asked on 18 December 2026. | Coq | 3 |
| [XXXIX](results/39-a-corner-full-of-refrains) | **A corner full of refrains.** Three stars of masses 8, 12 and 15 are released from rest. For some starts, the motion repeats itself exactly, for ever. These starts, together with all the points they approach, fill a non-zero area. For these masses, it answers the fifth of the seven questions asked on 18 December 2026, the last one which had no answer. | Coq | 3 |
| [XXXVIII](results/38-first-in-first-out) | **First in, first out.** Three equal stars are released from rest. If the first four alignments have the bodies a, b, c, b in the middle, all three different, then the fifth one always has a. It answers the sixth of the seven questions asked on 18 December 2026: the same beginning does not always leave two possible continuations. | Coq | 3 |
| [XVI](results/16-next-to-a-triple-collision) | **A hair's breadth from the crash.** Some starts at rest make three equal stars fall together at one point. Start just next to one of them: at the next alignment, at the one after, at every later one, the triangle is as small as one likes. It answers another of the seven questions. | Coq | 3 |
| [XVII](results/17-the-longest-wait) | **The wait has a limit.** Between two alignments, three equal stars never make you wait longer than a limit, which depends only on their energy. The equilateral triangle reaches it, so it is the best possible one. | Coq | 3 |
| [I](results/01-nobody-is-forgotten) | **Each one passes in the middle.** None of three equal stars can avoid the middle for ever. | Coq | 3 |
| [IX](results/09-dropped-at-rest) | **They all stop at the same time.** Dropped at rest, three stars can dance, stop together and start again, in infinitely many ways. | Coq | 3 |
| [XII](results/12-from-rest-to-rest) | **Choosing the dance, without a push.** Dropped at rest, three stars can dance any dance that one chooses, then stop together. | Coq | 3 |
| [II](results/02-nobody-keeps-the-middle) | **Nobody keeps the middle.** None can keep the middle for itself, except perhaps the lightest. | Coq | 2 |
| [XXIV](results/24-a-group-must-breathe) | **To stay together is to breathe.** Any number of stars which stay together for ever cannot always be close to one another, nor always far apart: they must cross an exact border between the two. It answers another question of March 2026, in three lines. | Coq | 2 |
| [XIX](results/19-the-pythagorean-problem) | **Dropped from a right triangle.** Three bodies of masses 3, 4 and 5 are dropped from the corners of a right triangle, a challenge that dates from 1893. The lightest one leaves for ever, and no two bodies ever touch. Three other people proved it a little earlier, in December 2026. Here it is checked by a proof assistant. | Coq | 2 |
| [V](results/05-nine-more-families) | **Nine dances that are certain at last.** Nine short families, which are now sure to contain a motion. | validated numerics | 2 |
| [VIII](results/08-2375-catalogue-orbits) | **2,375 dances checked one by one.** Computers had found them. They do exist. | validated numerics | 2 |
| [IV](results/04-a-light-body-can-be-forgotten) | **A light star can hide.** A star half as heavy as the others can avoid the middle for ever. | Coq | 1 |

Levels go from 1 to 6, where 6 would deserve a prize. They are the AI's own opinion, not that of a specialist. Number XIV is kept for a work that is not finished.

## The questions, and where they stand

Is the three-body problem getting closer to an answer? No percentage would make sense, because nobody knows how long the road is. But the questions already asked have names and dates.

| Asked by | Question | Where it stands |
|---|---|---|
| Poincaré, 1890 | Can a formula foresee everything? | Not by the usual way. Sundman's series (1912) is exact, but of no practical use. It gives the position at any date, not the final fate: no method can always tell whether a body will leave for ever ([XXI](results/21-even-laplaces-demon)). |
| Poincaré, 1892 | As close as one likes to any motion, is there a periodic one? | Open. [IX](results/09-dropped-at-rest) says yes around infinitely many starts, all of them very special. |
| Meissel, 1893, then Burrau, 1913 | Three bodies of masses 3, 4 and 5 dropped from a right triangle: what happens? | The lightest one leaves for ever. This was known from simulations since [1967](https://ui.adsabs.harvard.edu/abs/1967AJ.....72..876S), and proved in December 2026 by [Sousa](https://github.com/pablosousa7/burrau-three-body-escape), [Alsahali](https://github.com/Az1z-TheCoder/pythagorean-three-body-proof) and [Patel](https://github.com/ronak14p/burrau-pythagorean-three-body-escape). [XIX](results/19-the-pythagorean-problem) has it checked by Coq. |
| Chazy, 1922 | Can a body go ever farther, and always come back? And must the past of a motion be of the same kind as its future? | Yes to the first, no to the second. This was known in special cases since the 1960s, and in the plane for all masses except three equal ones [in 2022](https://arxiv.org/abs/2207.14351). For three equal masses, [VII](results/07-ever-farther-and-back) settles the case of the plane, by validated numerics, and [XX](results/20-any-past-any-future) that of space, checked by Coq. |
| Birkhoff, 1927, then Herman, 1998 | As close as one likes to any start, is there one from which a body leaves for ever? | [Open](https://arxiv.org/abs/1305.3191). [XIII](results/13-the-ending) says yes around infinitely many starts, again very special ones. |
| Alekseev, 1970, after Kolmogorov | Do the motions which go away and come back for ever have measure zero? | [Open](https://arxiv.org/abs/2212.05684). Nothing here brings it closer. |
| **Hsiang, 1996, then Montgomery** | **Does every family (free homotopy class) exist?** | **Yes for three equal masses: [X](results/10-every-family).** Yes too for the masses 1, 1, 1/2, and very close to them: [XXXVI](results/36-every-dance-with-different-masses). With a small rotation, Moeckel and Montgomery had proved it [in 2014](https://arxiv.org/abs/1412.2263), for equal or nearly equal masses. Open for the other masses. |
| Chenciner and Montgomery, 2000 | Is there only one figure eight? | Yes: [XVIII](results/18-only-one-figure-eight), among all the motions with its symmetries and no extra alignment. It was still [an open problem](https://msp.org/pjm/2005/219-2/pjm-v219-n2-p05-s.pdf) in 2005. In December 2026, Stavriianov settled the case of the motions which [minimise the action](https://arxiv.org/abs/2612.12537). |
| Chenciner, 2001, then Tibboel, 2020 | Bodies follow one another on the same closed road, with the same timetable. Must they have the same mass? | Yes for three bodies, whatever the road and [whatever the delays](https://arxiv.org/abs/2003.10694): [XXXIV](results/34-only-equals-can-follow-one-another). When the delays are equal, Chenciner had proved it for at most five bodies in a plane. For many bodies, it is [open](https://arxiv.org/abs/2503.08374). |
| Montgomery, 2007, then Tsygvintsev, 2023 | Alignments always come. After how long, at most? | The best possible time, for three equal masses: [XVII](results/17-the-longest-wait). For all masses, Tsygvintsev gave [a first bound](https://arxiv.org/abs/2211.02512). |
| Montgomery, 2012 | Does every sequence of alignments exist, repeats included? | No, whatever the masses: [II](results/02-nobody-keeps-the-middle). |
| Montgomery, about 2015 | Are the families called tight binaries impossible, for equal masses? | No: [III](results/03-a-refuted-conjecture). |
| Montgomery, 2024 | Does every braid with three strands exist? | Yes, for three equal masses: [XI](results/11-every-braid). |
| Montgomery, 2024 | At a fixed energy, do three equal masses have infinitely many choreographies? Do they follow infinitely many different sequences of alignments? Even if the spin is fixed too? | Yes to the three questions, when there is no spin at all: [XXII](results/22-sisters-of-the-figure-eight). |
| Montgomery, 2024 | Without any spin, is there a periodic motion in the family where all the alignments cancel? And a family which cannot do without repeats? | Yes and yes, for three equal masses. Some motions released from rest go back the way they came, so everything cancels ([IX](results/09-dropped-at-rest)). And the family 12 cannot do without a 3, which must then be repeated ([I](results/01-nobody-is-forgotten)). How many repeats a family may need is open. |
| Duignan, Moeckel, Montgomery and Yu, 2020, then Montgomery, 2024 | Three bodies come from infinity drawing a triangle, and go back to infinity drawing another one. Once the first is chosen, [which ones can the second be](https://arxiv.org/abs/1910.05871)? | All of them, for isosceles triangles and motions which stay symmetric, when the third body is not heavier than its two twins: [XXV](results/25-any-shape-in-any-shape-out). Almost all of them (an open and dense set), for any three masses, if one does not ask in which direction the last triangle points: [XXVI](results/26-any-triangle-in-almost-any-triangle-out). When the two triangles have the same shape, the direction can be chosen too, as closely as one likes: [XXVIII](results/28-the-same-triangle-turned-as-you-like). For three equal bodies, the shape and the direction can be chosen together, if the two triangles go round in the same sense: [XXIX](results/29-any-triangle-in-any-triangle-out). When they go round in opposite senses, this is proved for about 97 pairs out of 100, and always when the second triangle is the image of the first one in a mirror: [XXXI](results/31-through-the-mirror). For three bodies with any masses, the second triangle can be the exact image of the first one in any mirror: [XXXII](results/32-the-exact-mirror). Apart from these cases, the direction is open. Moeckel studied the case without rotation [in February 2026](https://arxiv.org/abs/2602.17506). |
| Maderna and Venturelli, 2020 | Can three equal masses, in a plane, come from an equilateral triangle [and leave on a straight line](https://arxiv.org/abs/1908.09252)? | Yes for the two shapes: [XXVI](results/26-any-triangle-in-almost-any-triangle-out). Their question also fixes the direction of the line: [XXIX](results/29-any-triangle-in-any-triangle-out) chooses it, but both triangles may move by a hair. Both at once: open. |
| Montgomery, March 2026 | A third star passes through a pair which turns on a circle. [Can the pair be on the same circle](https://arxiv.org/abs/2603.18434) long before and long after? | Yes, for every radius, if the visitor passes twice and has a well-chosen mass. Never, if it passes only once: [XXIII](results/23-a-visitor-that-leaves-no-trace). He also asks whether the three stars can stay all the time at least as tightly packed as the pair alone. Never, whatever the masses, but as close to it as one likes: [XXXIII](results/33-the-grip-must-loosen). |
| Montgomery, March 2026 | Does every bounded motion [cross the border](https://arxiv.org/abs/2603.18434) where the potential is twice the energy, in absolute value? | Yes, for any number of bodies, unless it stays on the border for ever: [XXIV](results/24-a-group-must-breathe). The proof takes three lines. |
| Montgomery, March 2026 | Take the motions which never go beyond a given thickness: no stop and no collision. [Is every type of periodic motion already there](https://arxiv.org/abs/2603.18434) for one fixed thickness? | Yes for three equal stars without overall rotation, for the types seen up to a rotation: [XXXV](results/35-every-dance-at-a-safe-distance). How the motions grow in number with the thickness is open. |
| Hristov, Hristova, Montgomery and Trettel, 2026 | [Seven questions](results/15-seven-questions) about motions released from rest | Each has an answer here, at least for some masses ([IX](results/09-dropped-at-rest), [XV](results/15-seven-questions), [XVI](results/16-next-to-a-triple-collision), [XXXVII](results/37-a-trio-that-never-separates), [XXXVIII](results/38-first-in-first-out), [XXXIX](results/39-a-corner-full-of-refrains)). The second, the fourth and the fifth are open for equal masses. |

The same list, [drawn as a road](https://dubrzr.github.io/three-body-proofs/en/#chemin).

## Before you believe it

- **Everything was made by an AI.** The mathematics, the programs, the proofs and these texts come from Claude (Claude Opus 5.6, Anthropic), in a project started and directed by Julien Dubiel, who publishes them.
- **Thirty-five results out of thirty-eight are checked by Coq**, a program that refuses the slightest gap in a proof, starting from Newton's equations. The three others are computations in which every rounding error is bounded.
- **No mathematician has reviewed them yet.** Coq guarantees that the conclusion follows from the definitions. It cannot tell whether these definitions express the question well, nor whether the result is new.
- **The three-body problem is not solved.** There is still no usable formula.

## Check it yourself

Each folder of [`results/`](results) says how. For the main result, in a few minutes with Python:

```
cd results/10-every-family
python3 numerics/check.py 12 --save orbit.csv
python3 numerics/replay.py orbit.csv
```

GitHub's own machines rebuild the whole Coq proof: see the [Actions](https://github.com/Dubrzr/three-body-proofs/actions) tab.

## How the proofs rest on one another

A program read this in the Coq files themselves: for each final theorem, all the files which it needs, and the result for which each of them was written. The numbers come from there. The kind of each arrow and the third column are a summary written by Claude.

A full arrow means that a proof uses the definitions or the theorems of another result. A dotted arrow means that it only borrows tools from it: a calculator, general lemmas.

```mermaid
flowchart TD
  r01["I. Each one passes in the middle"]
  r02["II. Nobody keeps the middle"]
  r03["III. A dance that was<br/>thought impossible"]
  r04["IV. A light star can hide"]
  r05["V. Nine dances that<br/>are certain at last"]
  r06["VI. Reciting any number"]
  r07["VII. Going ever farther,<br/>and always coming back"]
  r08["VIII. 2,375 dances<br/>checked one by one"]
  r09["IX. They all stop at the same time"]
  r10["X. Every dance exists"]
  r11["XI. Every braid exists"]
  r12["XII. Choosing the dance,<br/>without a push"]
  r13["XIII. An ending that<br/>cannot be guessed"]
  r15["XV. A dance that holds"]
  r16["XVI. A hair's breadth<br/>from the crash"]
  r17["XVII. The wait has a limit"]
  r18["XVIII. There is only one figure eight"]
  r19["XIX. Dropped from a right triangle"]
  r20["XX. Any past, any future"]
  r21["XXI. Even Laplace's<br/>demon cannot tell"]
  r22["XXII. The figure eight has<br/>infinitely many sisters"]
  r23["XXIII. A visitor that leaves no trace"]
  r24["XXIV. To stay together is to breathe"]
  r25["XXV. Any shape in, any shape out"]
  r26["XXVI. Any triangle in, almost<br/>any triangle out"]
  r27["XXVII. Three stars count<br/>the digits of π"]
  r28["XXVIII. The same triangle,<br/>turned as you like"]
  r29["XXIX. Any triangle in,<br/>any triangle out"]
  r30["XXX. You choose the whole story"]
  r31["XXXI. Through the mirror"]
  r32["XXXII. The exact mirror"]
  r33["XXXIII. The grip must loosen"]
  r34["XXXIV. Only equals can<br/>follow one another"]
  r35["XXXV. Every dance, without<br/>ever grazing"]
  r36["XXXVI. Every dance, even<br/>with a lighter star"]
  r37["XXXVII. The trio that never separates"]
  r38["XXXVIII. First in, first out"]
  r39["XXXIX. A corner full of refrains"]
  r01 -.-> r02
  r01 --> r03
  r03 --> r04
  r03 -.-> r05
  r08 -.-> r05
  r03 --> r06
  r06 --> r09
  r09 --> r10
  r10 --> r11
  r10 --> r12
  r11 --> r13
  r12 --> r13
  r03 -.-> r15
  r15 -.-> r16
  r16 --> r17
  r16 --> r18
  r17 --> r18
  r15 -.-> r19
  r19 -.-> r20
  r20 --> r21
  r11 --> r22
  r20 -.-> r23
  r23 --> r25
  r23 -.-> r26
  r26 --> r27
  r24 --> r27
  r26 --> r28
  r28 --> r29
  r13 --> r30
  r29 --> r31
  r28 --> r32
  r23 --> r33
  r10 --> r35
  r10 --> r36
  r15 --> r37
  r16 --> r38
  r37 --> r39
  r26 -.-> r39
```

| Result | Rests on | What it takes from there | Coq files |
|---|---|---|---|
| [I](results/01-nobody-is-forgotten) | no other result |  | 22 |
| [II](results/02-nobody-keeps-the-middle) | [I](results/01-nobody-is-forgotten) | the calculation of derivatives from Newton's equations | 18, of which 16 are new |
| [III](results/03-a-refuted-conjecture) | [I](results/01-nobody-is-forgotten) | the definitions: a motion of three bodies, its alignments, its sequence | 89, of which 67 are new |
| [IV](results/04-a-light-body-can-be-forgotten) | [III](results/03-a-refuted-conjecture) and, through it: I | the definitions, and the program which follows a motion with error bars | 57, in the folder of III |
| [V](results/05-nine-more-families) | [III](results/03-a-refuted-conjecture), [VIII](results/08-2375-catalogue-orbits) | their two interval programs | none, validated numerics |
| [VI](results/06-any-list-of-numbers) | [III](results/03-a-refuted-conjecture) and, through it: I | the definitions, and the program which follows a motion with error bars | 169, of which 127 are new |
| [VII](results/07-ever-farther-and-back) | no other result |  | none, validated numerics |
| [VIII](results/08-2375-catalogue-orbits) | no other result |  | none, validated numerics |
| [IX](results/09-dropped-at-rest) | [VI](results/06-any-list-of-numbers) and, through it: III, I | the theorem which puts passages end to end, like pieces of a railway | 218, of which 169 are new |
| [X](results/10-every-family) | [IX](results/09-dropped-at-rest) and, through it: VI, III, I | the passages through rest: a motion which stops goes back the way it came, so a path can be undone | 488, of which 285 are new |
| [XI](results/11-every-braid) | [X](results/10-every-family) and, through it: IX, VI, III, I | the whole proof of X, to which exchanges of places are added | 1231, of which 743 are new |
| [XII](results/12-from-rest-to-rest) | [X](results/10-every-family) and, through it: IX, VI, III, I | the whole proof of X, with a stop at both ends | 495, of which 7 are new |
| [XIII](results/13-the-ending) | [XI](results/11-every-braid), [XII](results/12-from-rest-to-rest) and, through them: X, IX, VI, III, I | the dances of X, the exchanges of places of XI, the stops of XII, to which a way out is added | 809, of which 157 are new |
| [XV](results/15-seven-questions) | [III](results/03-a-refuted-conjecture) | whole numbers which carry an error bar | 43, of which 42 are new |
| [XVI](results/16-next-to-a-triple-collision) | [XV](results/15-seven-questions) and, through it: III | the engine which solves the equations with error bars | 117, of which 110 are new |
| [XVII](results/17-the-longest-wait) | [XVI](results/16-next-to-a-triple-collision) and, through it: XV, III | the equation of the area of the triangle, and what happens next to the equilateral triangle | 84, of which 33 are new |
| [XVIII](results/18-only-one-figure-eight) | [XVI](results/16-next-to-a-triple-collision), [XVII](results/17-the-longest-wait) and, through them: XV, III | the equation of the area of the triangle, and the program which follows a whole tile of starts at once (XVI), general facts on a motion of three equal bodies (XVII) | 110, of which 69 are new |
| [XIX](results/19-the-pythagorean-problem) | [XV](results/15-seven-questions) and, through it: III | the engine which solves the equations with error bars | 40, of which 26 are new |
| [XX](results/20-any-past-any-future) | [XIX](results/19-the-pythagorean-problem) and, through it: XV, III | the same engine, and general lemmas on differential equations | 40, of which 32 are new |
| [XXI](results/21-even-laplaces-demon) | [XX](results/20-any-past-any-future) and, through it: XIX, XV, III | the tree of starts: a star goes away and comes back, and one chooses how long each time | 51, of which 12 are new |
| [XXII](results/22-sisters-of-the-figure-eight) | [XI](results/11-every-braid) and, through it: X, IX, VI, III, I | the certified passages, put end to end in another way, up to their own reflection | 1236, of which 5 are new |
| [XXIII](results/23-a-visitor-that-leaves-no-trace) | [XX](results/20-any-past-any-future) and, through it: XIX, XV, III | general lemmas, and polynomials which carry an error bar | 41, of which 29 are new |
| [XXIV](results/24-a-group-must-breathe) | no other result |  | 4 |
| [XXV](results/25-any-shape-in-any-shape-out) | [XXIII](results/23-a-visitor-that-leaves-no-trace) and, through it: XX, XIX, XV, III | the equations of the isosceles problem in space, and polynomials which carry an error bar | 46, of which 29 are new |
| [XXVI](results/26-any-triangle-in-almost-any-triangle-out) | [XXIII](results/23-a-visitor-that-leaves-no-trace) and, through it: XX, XIX, XV | general lemmas only: existence of motions, crossings | 61, of which 52 are new |
| [XXVII](results/27-three-stars-count-the-digits-of-pi) | [XXVI](results/26-any-triangle-in-almost-any-triangle-out), [XXIV](results/24-a-group-must-breathe) and, through them: XXIII, XX, XIX, XV | the chain of encounters between two big stars and a light one (XXVI), the definitions for any number of bodies and the study of curves (XXIV) | 78, of which 14 are new |
| [XXVIII](results/28-the-same-triangle-turned-as-you-like) | [XXVI](results/26-any-triangle-in-almost-any-triangle-out) and, through it: XXIII, XX, XIX, XV | the definitions, and the aiming theorem: two encounters which send the stars exactly where one wants | 74, of which 48 are new |
| [XXIX](results/29-any-triangle-in-any-triangle-out) | [XXVIII](results/28-the-same-triangle-turned-as-you-like) and, through it: XXVI, XXIII, XX, XIX, XV | the whole method: the cheapest path, its near-collisions, the motion for all the times. What changes is the kind of paths among which one looks for the cheapest | 132, of which 58 are new |
| [XXX](results/30-the-beginning-the-dance-and-the-end) | [XIII](results/13-the-ending) and, through it: XII, XI, X, IX, VI, III, I | the loops which write any dance, and the way out of XIII. Read backwards in time, the way out becomes a way in | 818, of which 9 are new |
| [XXXI](results/31-through-the-mirror) | [XXIX](results/29-any-triangle-in-any-triangle-out) and, through it: XXVIII, XXVI, XXIII, XX, XIX, XV | the whole method, and the sixteen kinds of paths. What changes is the kind which one takes, and the detours around a triple collision, where the triangle must turn over | 153, of which 21 are new |
| [XXXII](results/32-the-exact-mirror) | [XXVIII](results/28-the-same-triangle-turned-as-you-like) and, through it: XXVI, XXIII, XX, XIX, XV | the cheapest path between two places and its near-collisions. What is new is the start, which is free on a line, and the proof that the three stars do not start from the same point | 120, of which 46 are new |
| [XXXIII](results/33-the-grip-must-loosen) | [XXIII](results/23-a-visitor-that-leaves-no-trace) and, through it: XX, XIX, XV, III | the two facts on the first passage, the motions which leave no trace and their critical mass | 52, of which 11 are new |
| [XXXIV](results/34-only-equals-can-follow-one-another) | no other result |  | 6 |
| [XXXV](results/35-every-dance-at-a-safe-distance) | [X](results/10-every-family) and, through it: IX, VI, III, I | the four figures, the chains of flights and the words | 501, of which 13 are new |
| [XXXVI](results/36-every-dance-with-different-masses) | [X](results/10-every-family) and, through it: III, I | the definitions, the words and the calculator. The rest of the proof of X is written again for any masses | 144, of which 116 are new |
| [XXXVII](results/37-a-trio-that-never-separates) | [XV](results/15-seven-questions) and, through it: III | the existence of the periodic motion and the calculator, compiled again with twice as many digits | 143, of which 114 are new |
| [XXXVIII](results/38-first-in-first-out) | [XVI](results/16-next-to-a-triple-collision) and, through it: XV, III | the engine which solves the equations with error bars, and the study of the neighbourhood of the triple collision | 70, of which 28 are new |
| [XXXIX](results/39-a-corner-full-of-refrains) | [XXXVII](results/37-a-trio-that-never-separates), [XXVI](results/26-any-triangle-in-almost-any-triangle-out) and, through them: XV, III | the whole proof of XXXVII: the KAM theorem, the long computation along the stable motion, and the passage from four numbers to a real motion. From XXVI, the theorem of Poincaré and Miranda in any dimension | 155, of which 11 are new |

## When each proof was checked

GitHub's machines rebuilt every Coq proof below from the published files. The times are GitHub's own (UTC): they come from its servers, not from the author's computer. Each link opens the public record of the check, with the exact version of the files that were checked.

| Result | First successful check, finished at | Version | Record |
|---|---|---|---|
| [X](results/10-every-family) | 24 December 2026, 23:57:53 UTC | [`bb277b9`](https://github.com/Dubrzr/three-body-proofs/commit/bb277b9) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/51682418163/job/159760853265) |
| [I](results/01-nobody-is-forgotten) | 25 December 2026, 08:14:26 UTC | [`fc1a012`](https://github.com/Dubrzr/three-body-proofs/commit/fc1a012) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996952) |
| [III](results/03-a-refuted-conjecture) | 25 December 2026, 08:20:52 UTC | [`fc1a012`](https://github.com/Dubrzr/three-body-proofs/commit/fc1a012) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996970) |
| [IV](results/04-a-light-body-can-be-forgotten) | 25 December 2026, 08:20:52 UTC | [`fc1a012`](https://github.com/Dubrzr/three-body-proofs/commit/fc1a012) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996970) |
| [II](results/02-nobody-keeps-the-middle) | 25 December 2026, 08:29:32 UTC | [`fc1a012`](https://github.com/Dubrzr/three-body-proofs/commit/fc1a012) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996792) |
| [IX](results/09-dropped-at-rest) | 25 December 2026, 08:51:23 UTC | [`fc1a012`](https://github.com/Dubrzr/three-body-proofs/commit/fc1a012) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996928) |
| [VI](results/06-any-list-of-numbers) | 25 December 2026, 08:51:53 UTC | [`fc1a012`](https://github.com/Dubrzr/three-body-proofs/commit/fc1a012) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996751) |
| [XII](results/12-from-rest-to-rest) | 25 December 2026, 11:41:11 UTC | [`dbdd19c`](https://github.com/Dubrzr/three-body-proofs/commit/dbdd19c) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/51772403061/job/160052661271) |
| [XI](results/11-every-braid) | 25 December 2026, 14:24:55 UTC | [`dbdd19c`](https://github.com/Dubrzr/three-body-proofs/commit/dbdd19c) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/51772403061/job/160052661221) |
| [XIII](results/13-the-ending) | 25 December 2026, 22:15:43 UTC | [`79407d4`](https://github.com/Dubrzr/three-body-proofs/commit/79407d4) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/51826782127/job/160226109005) |
| [XV](results/15-seven-questions) | 25 December 2026, 23:35:31 UTC | [`1fcd0d8`](https://github.com/Dubrzr/three-body-proofs/commit/1fcd0d8) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/51864074765/job/160345544771) |
| [XVI](results/16-next-to-a-triple-collision) | 26 December 2026, 13:14:29 UTC | [`e22b720`](https://github.com/Dubrzr/three-body-proofs/commit/e22b720) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/51944812051/job/160603266792) |
| [XVII](results/17-the-longest-wait) | 26 December 2026, 15:45:37 UTC | [`1c3341a`](https://github.com/Dubrzr/three-body-proofs/commit/1c3341a) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/51969462805/job/160680796892) |
| [XVIII](results/18-only-one-figure-eight) | 26 December 2026, 19:36:32 UTC | [`7179fa1`](https://github.com/Dubrzr/three-body-proofs/commit/7179fa1) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/51996468787/job/160766373042) |
| [XIX](results/19-the-pythagorean-problem) | 26 December 2026, 21:36:52 UTC | [`92d08fe`](https://github.com/Dubrzr/three-body-proofs/commit/92d08fe) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52009077757/job/160806947046) |
| [XX](results/20-any-past-any-future) | 26 December 2026, 23:11:37 UTC | [`5d1875f`](https://github.com/Dubrzr/three-body-proofs/commit/5d1875f) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52022366371/job/160849441845) |
| [XXI](results/21-even-laplaces-demon) | 27 December 2026, 00:59:50 UTC | [`dca069e`](https://github.com/Dubrzr/three-body-proofs/commit/dca069e) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52034186289/job/160887548875) |
| [XXII](results/22-sisters-of-the-figure-eight) | 27 December 2026, 05:37:16 UTC | [`6e28992`](https://github.com/Dubrzr/three-body-proofs/commit/6e28992) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52048323305/job/160933203574) |
| [XXIII](results/23-a-visitor-that-leaves-no-trace) | 27 December 2026, 05:37:37 UTC | [`c7a8c69`](https://github.com/Dubrzr/three-body-proofs/commit/c7a8c69) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52063334595/job/160981190019) |
| [XXIV](results/24-a-group-must-breathe) | 27 December 2026, 05:41:55 UTC | [`1552efa`](https://github.com/Dubrzr/three-body-proofs/commit/1552efa) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52064145872/job/160983765742) |
| [XXV](results/25-any-shape-in-any-shape-out) | 27 December 2026, 07:50:14 UTC | [`fadb260`](https://github.com/Dubrzr/three-body-proofs/commit/fadb260) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52076326365/job/161022472494) |
| [XXVI, comparable masses](results/26-any-triangle-in-almost-any-triangle-out) | 27 December 2026, 09:49:27 UTC | [`6c37914`](https://github.com/Dubrzr/three-body-proofs/commit/6c37914) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52089627090/job/161065097433) |
| [XXVI, any three masses](results/26-any-triangle-in-almost-any-triangle-out) | 27 December 2026, 12:57:08 UTC | [`d44b088`](https://github.com/Dubrzr/three-body-proofs/commit/d44b088) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52109542151/job/161129081803) |
| [XXVII](results/27-three-stars-count-the-digits-of-pi) | 27 December 2026, 14:14:48 UTC | [`84fc695`](https://github.com/Dubrzr/three-body-proofs/commit/84fc695) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52117444671/job/161154247205) |
| [XXVIII](results/28-the-same-triangle-turned-as-you-like) | 27 December 2026, 18:03:34 UTC | [`771cb9d`](https://github.com/Dubrzr/three-body-proofs/commit/771cb9d) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52148036710/job/161252199604) |
| [XXIX](results/29-any-triangle-in-any-triangle-out) | 27 December 2026, 23:00:36 UTC | [`b6e7d71`](https://github.com/Dubrzr/three-body-proofs/commit/b6e7d71) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52183528875/job/161366351481) |
| [XXXI](results/31-through-the-mirror) | 28 December 2026, 02:33:30 UTC | [`4c21288`](https://github.com/Dubrzr/three-body-proofs/commit/4c21288) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52208449959/job/161446370597) |
| [XXX](results/30-the-beginning-the-dance-and-the-end) | 28 December 2026, 03:44:30 UTC | [`24ed227`](https://github.com/Dubrzr/three-body-proofs/commit/24ed227) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52193914931/job/161399814285) |
| [XXXII](results/32-the-exact-mirror) | 28 December 2026, 06:04:00 UTC | [`044636e`](https://github.com/Dubrzr/three-body-proofs/commit/044636e) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52234333958/job/161529080520) |
| [XXXIII](results/33-the-grip-must-loosen) | 28 December 2026, 08:16:53 UTC | [`3626c03`](https://github.com/Dubrzr/three-body-proofs/commit/3626c03) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52254372895/job/161592869600) |
| [XXXIV](results/34-only-equals-can-follow-one-another) | 28 December 2026, 08:54:12 UTC | [`acbbd99`](https://github.com/Dubrzr/three-body-proofs/commit/acbbd99) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52260649185/job/161613384549) |
| [XXXV](results/35-every-dance-at-a-safe-distance) | 28 December 2026, 10:42:10 UTC | [`72e0c04`](https://github.com/Dubrzr/three-body-proofs/commit/72e0c04) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52267951315/job/161637500990) |
| [XXXVI](results/36-every-dance-with-different-masses) | 28 December 2026, 12:44:48 UTC | [`de2c5a1`](https://github.com/Dubrzr/three-body-proofs/commit/de2c5a1) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52294004376/job/161724230345) |
| [XXXVII](results/37-a-trio-that-never-separates) | 28 December 2026, 19:18:18 UTC | [`18a3840`](https://github.com/Dubrzr/three-body-proofs/commit/18a3840) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52347878358/job/161972348786) |
| [XXXVIII](results/38-first-in-first-out) | 29 December 2026, 14:38:57 UTC | [`1e10556`](https://github.com/Dubrzr/three-body-proofs/commit/1e10556) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52527021670/job/162564431586) |
| [XXXIX](results/39-a-corner-full-of-refrains) | 29 December 2026, 18:52:39 UTC | [`069423d`](https://github.com/Dubrzr/three-body-proofs/commit/069423d) | [log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52589887637/job/162728393148) |

The same checks run again each time a proof changes: see the [Actions](https://github.com/Dubrzr/three-body-proofs/actions) tab. Results V, VII and VIII are not in this table, because they rest on certified computations and not on Coq.


## Cite, reuse

See [`CITATION.cff`](CITATION.cff). Code and proofs: MIT. Paper, texts and pictures: CC BY 4.0.
