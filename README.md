# Three bodies, one AI, forty-one results

**English** | [Français](README.fr.md)

[![Three bodies on their orbit, and the sequence of numbers that they write](page/preview.jpg)](https://dubrzr.github.io/three-body-proofs/en/)

**Three bodies of equal mass attract each other. Does every dance that one can imagine really exist?** The mathematician Richard Montgomery has been asking this for more than twenty years. This repository holds forty-one results on this question and its neighbours, with their proofs. These proofs were found by an AI, Claude, in December 2026.

- **Curious?** [Films without formulas](https://dubrzr.github.io/three-body-proofs/en/), [a simulation to play with](https://dubrzr.github.io/three-body-proofs/three-body-problem-simulation/), and a short answer: [is the three-body problem solved?](https://dubrzr.github.io/three-body-proofs/is-the-three-body-problem-solved/)
- **A mathematician?** [The main paper, 6 pages](results/10-every-family/paper/paper.pdf), [its statement in Coq](results/10-every-family/coq/AllFamilies.v), and [fourteen short papers, made to be read without opening the code](https://dubrzr.github.io/three-body-proofs/papers/). [Report an error](https://github.com/Dubrzr/three-body-proofs/issues).

## The results

When three bodies are on a line, one of them is in the middle. Write down its number each time and you get a sequence: 3, 1, 2, 3, 2… Almost everything below is about these sequences, for three equal masses without overall rotation (zero angular momentum).

The last column gives the date of the first check by Coq, on GitHub's machines. The link opens the log.

| | What is proved | Importance | Checked |
|---|---|---|---|
| [X](results/10-every-family) | **Every dance exists.** Compose any sequence of alignments: three equal stars can dance it. *Question: Hsiang, 1996, then Montgomery.* [Paper, 6 pages](results/10-every-family/paper/paper.pdf) | 5 | [24 Dec., 23:57 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/51682418163/job/159760853265) |
| [XLII](results/42-every-braid-of-n-stars) | **Any knot, with enough stars.** Two suns and as many small stars as you like can weave any braid and tie any knot, without ever touching. Coq checks the motion of one star, the rest is a proof by hand. *Question: Montgomery, 2024, for very unequal masses.* [Paper, 8 pages](results/42-every-braid-of-n-stars/paper/braids.pdf) | 5 | in part, [30 Dec., 21:40 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52829920079/job/163536728705) |
| [XXVI](results/26-any-triangle-in-almost-any-triangle-out) | **Any triangle in, almost any triangle out.** Any masses. The stars come from infinity drawing a triangle, and leave drawing almost any other one. *Question: Duignan, Moeckel, Montgomery and Yu, 2020, for the shapes.* [Paper, 4 pages](results/26-any-triangle-in-almost-any-triangle-out/paper/triangles.pdf) | 5 | [27 Dec., 12:57 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52109542151/job/161129081803) |
| [XXIX](results/29-any-triangle-in-any-triangle-out) | **Any triangle in, any triangle out.** Equal masses: from any triangle to any other one, with its shape and its direction, if both go round in the same sense. *Question: the same, for equal masses.* [Paper, 3 pages](results/29-any-triangle-in-any-triangle-out/paper/anypair.pdf) | 5 | [27 Dec., 23:00 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52183528875/job/161366351481) |
| [III](results/03-a-refuted-conjecture) | **A dance that was thought impossible.** Its alignments reduce to 2, 3, 2, 3 and so on. It was conjectured that no motion does this. *Question: Montgomery, around 2015.* | 4 | [25 Dec., 08:20 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996970) |
| [VI](results/06-any-list-of-numbers) | **Reciting any number.** Dictate any list of numbers, a motion recites it. | 4 | [25 Dec., 08:51 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996751) |
| [VII](results/07-ever-farther-and-back) | **Going ever farther, and always coming back.** A star can leave farther and farther, without any limit, and come back each time. *Question: Chazy, 1922.* | 4 | certified computation |
| [XI](results/11-every-braid) | **Every braid exists.** Through time, three equal stars can draw any braid on three strands. *Question: Montgomery, 2024.* [Paper, 4 pages](results/11-every-braid/paper/braids.pdf) | 4 | [25 Dec., 14:24 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/51772403061/job/160052661221) |
| [XL](results/40-from-big-bang-to-big-crunch) | **From Big Bang to Big Crunch.** Three equal stars burst out of one point, dance the dance of your choice, and fall back together into one point. *Question: Montgomery, 2012, for equal masses, once repeats are erased.* [Paper, 3 pages](results/40-from-big-bang-to-big-crunch/paper/bigbang.pdf) | 4 | [30 Dec., 12:29 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52738821114/job/163226590186) |
| [XXXVII](results/37-a-trio-that-never-separates) | **The trio that never separates.** Masses 8, 12, 15, released from rest: a whole region of starts where nobody ever leaves. *Question: Hristov, Hristova, Montgomery and Trettel, 2026, no. 4.* | 4 | [28 Dec., 19:18 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52347878358/job/161972348786) |
| [XXXVI](results/36-every-dance-with-different-masses) | **Every dance, even with a lighter star.** As in X, for the masses 1, 1 and 1/2, and for all those which are close to them. | 4 | [28 Dec., 12:44 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52294004376/job/161724230345) |
| [XXXII](results/32-the-exact-mirror) | **The exact mirror.** Any masses: the stars leave towards the image of their triangle in a mirror, exactly. | 4 | [28 Dec., 06:04 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52234333958/job/161529080520) |
| [XXXI](results/31-through-the-mirror) | **Through the mirror.** Equal masses, triangles which go round in opposite senses: 97 pairs out of 100 are possible. | 4 | [28 Dec., 02:33 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52208449959/job/161446370597) |
| [XXVIII](results/28-the-same-triangle-turned-as-you-like) | **The same triangle, turned as you like.** Any masses: the stars leave drawing the same triangle, turned by the angle of your choice. | 4 | [27 Dec., 18:03 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52148036710/job/161252199604) |
| [XXVII](results/27-three-stars-count-the-digits-of-pi) | **Three stars count the digits of π.** A light star goes back and forth between two big ones 3, 31, 314, 3141 times, according to its weight. | 4 | [27 Dec., 14:14 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52117444671/job/161154247205) |
| [XVIII](results/18-only-one-figure-eight) | **There is only one figure eight.** The famous dance on a curve shaped like an 8, known since 2000, is the only one of its kind. *Question: Chenciner and Montgomery, 2000.* [Paper, 5 pages](results/18-only-one-figure-eight/paper/only-one-figure-eight.pdf) | 4 | [26 Dec., 19:36 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/51996468787/job/160766373042) |
| [XXII](results/22-sisters-of-the-figure-eight) | **The figure eight has infinitely many sisters.** Infinitely many dances where three equal stars follow one another on one curve, without any overall rotation. *Question: Montgomery, 2024.* [Paper, 3 pages](results/22-sisters-of-the-figure-eight/paper/sisters-of-the-figure-eight.pdf) | 4 | [27 Dec., 05:37 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52048323305/job/160933203574) |
| [XXX](results/30-the-beginning-the-dance-and-the-end) | **You choose the whole story.** Choose the star which comes, the dance, and the star which leaves for ever. | 4 | [28 Dec., 03:44 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52193914931/job/161399814285) |
| [XIII](results/13-the-ending) | **An ending that cannot be guessed.** However closely one looks, each of the three stars can be the one which is thrown out. *Question: Birkhoff, 1927, in part.* | 4 | [25 Dec., 22:15 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/51826782127/job/160226109005) |
| [XXV](results/25-any-shape-in-any-shape-out) | **Any shape in, any shape out.** In space, with twin stars: from any isosceles triangle to any other one. | 4 | [27 Dec., 07:50 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52076326365/job/161022472494) |
| [XXXV](results/35-every-dance-at-a-safe-distance) | **Every dance, without ever grazing.** All the dances of X, with a smallest distance and a smallest speed fixed beforehand. *Question: Montgomery, 2026.* | 3 | [28 Dec., 10:42 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52267951315/job/161637500990) |
| [XXXIV](results/34-only-equals-can-follow-one-another) | **Only equals can follow one another.** If three stars follow the same road with the same timetable, they have the same mass. *Question: Chenciner, 2001, then Tibboel, 2020.* [Paper, 2 pages](results/34-only-equals-can-follow-one-another/paper/follow.pdf) | 3 | [28 Dec., 08:54 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52260649185/job/161613384549) |
| [XXIII](results/23-a-visitor-that-leaves-no-trace) | **A visitor that leaves no trace.** A third star goes through two twins which turn on a circle, and leaves them on the same circle. *Question: Montgomery, 2026.* | 3 | [27 Dec., 05:37 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52063334595/job/160981190019) |
| [XXXIII](results/33-the-grip-must-loosen) | **The grip must loosen.** During such a visit, the three stars must loosen their grip, at least for a moment. *Question: Montgomery, 2026.* | 3 | [28 Dec., 08:16 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52254372895/job/161592869600) |
| [XXI](results/21-even-laplaces-demon) | **Even Laplace's demon cannot tell.** Will one of the stars leave? No method can answer every time, not even with exact numbers. | 3 | [27 Dec., 00:59 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52034186289/job/160887548875) |
| [XX](results/20-any-past-any-future) | **Any past, any future.** In space, the four possible pasts and the four possible futures go together in every way. *Question: Chazy, 1922.* | 3 | [26 Dec., 23:11 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52022366371/job/160849441845) |
| [XV](results/15-seven-questions) | **A dance that holds.** Masses 8, 12, 15: released from rest, they stop and start again for ever, and the motion is stable to first order. *Question: Hristov, Hristova, Montgomery and Trettel, 2026, no. 2.* [Paper, 7 pages](results/15-seven-questions/paper/seven-questions.pdf) | 3 | [25 Dec., 23:35 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/51864074765/job/160345544771) |
| [XXXIX](results/39-a-corner-full-of-refrains) | **A corner full of refrains.** Same masses: the starts whose motion repeats itself, together with their limits, fill an area. *Question: the same, no. 5.* | 3 | [29 Dec., 18:52 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52589887637/job/162728393148) |
| [XXXVIII](results/38-first-in-first-out) | **First in, first out.** Equal stars released from rest: after the alignments a, b, c, b there is always a. *Question: the same, no. 6.* | 3 | [29 Dec., 14:38 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52527021670/job/162564431586) |
| [XVI](results/16-next-to-a-triple-collision) | **A hair's breadth from the crash.** Right next to a triple collision, some order remains, at every alignment. *Question: the same, no. 7.* | 3 | [26 Dec., 13:14 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/51944812051/job/160603266792) |
| [XVII](results/17-the-longest-wait) | **The wait has a limit.** Between two alignments, three equal stars never wait longer than a known limit. *Question: Montgomery, 2007, then Tsygvintsev, 2023.* | 3 | [26 Dec., 15:45 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/51969462805/job/160680796892) |
| [I](results/01-nobody-is-forgotten) | **Each one passes in the middle.** None of three equal stars can avoid the middle for ever. [Paper, 3 pages](results/01-nobody-is-forgotten/paper/paper.pdf) | 3 | [25 Dec., 08:14 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996952) |
| [IX](results/09-dropped-at-rest) | **They all stop at the same time.** Released from rest, three equal stars can dance, stop together and start again, in infinitely many ways. *Question: Hristov, Hristova, Montgomery and Trettel, 2026, no. 1 and 3.* | 3 | [25 Dec., 08:51 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996928) |
| [XII](results/12-from-rest-to-rest) | **Choosing the dance, without a push.** Released from rest, three equal stars can dance the dance of your choice, then stop together. [Paper, 4 pages](results/12-from-rest-to-rest/paper/brake.pdf) | 3 | [25 Dec., 11:41 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/51772403061/job/160052661271) |
| [XLI](results/41-a-perfect-ring-or-none) | **A perfect ring, or none.** Masses on a circle turn as a rigid ring only if they are equal and evenly spaced. Chih-Yao Wu proved it first, in October 2026. A shorter proof, checked by Coq. *Question: Chenciner, 2004.* [Paper, 3 pages](results/41-a-perfect-ring-or-none/paper/ring.pdf) | 3 | [30 Dec., 11:32 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52740999837/job/163233909163) |
| [II](results/02-nobody-keeps-the-middle) | **Nobody keeps the middle.** None can keep the middle for itself, except perhaps the lightest. *Question: Montgomery, 2012.* | 2 | [25 Dec., 08:29 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996792) |
| [XXIV](results/24-a-group-must-breathe) | **To stay together is to breathe.** Any number of stars which stay together can be neither always close nor always far apart. *Question: Montgomery, 2026.* [Paper, 1 page](results/24-a-group-must-breathe/paper/crossing.pdf) | 2 | [27 Dec., 05:41 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52064145872/job/160983765742) |
| [XIX](results/19-the-pythagorean-problem) | **Dropped from a right triangle.** Masses 3, 4, 5: the lightest one leaves for ever. Others proved it in December 2026, Coq checks it here. *Question: Meissel, 1893, then Burrau, 1913.* | 2 | [26 Dec., 21:36 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/52009077757/job/160806947046) |
| [V](results/05-nine-more-families) | **Nine dances that are certain at last.** Nine short families, which are now sure to contain a motion. | 2 | certified computation |
| [VIII](results/08-2375-catalogue-orbits) | **2,375 dances checked one by one.** Computers had found them. They do exist. | 2 | certified computation |
| [IV](results/04-a-light-body-can-be-forgotten) | **A light star can hide.** A star half as heavy as the others can avoid the middle for ever. | 1 | [25 Dec., 08:20 UTC](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996970) |

Importance goes from 1 to 6, where 6 would deserve a prize. It is the AI's own opinion, not that of a specialist. Number XIV is kept for a work that is not finished.

**More details.** [The questions, and where they stand](QUESTIONS.md), from Poincaré to 2026. [What each proof borrows from the others, and when each one was checked, to the second](CHECKS.md).

## Before you believe it

- **Everything was made by an AI.** The mathematics, the programs, the proofs and these texts come from Claude (Claude Opus 5.6, Anthropic), in a project started and directed by Julien Dubiel, who publishes them.
- **Thirty-seven results out of forty-one are checked by Coq**, a program that refuses the slightest gap in a proof, starting from Newton's equations. The four others rest on computations in which every rounding error is bounded, and for some of them on a few pages of ordinary proof. In XLII, Coq checks the motion of one star, and the step to N bodies is a proof by hand.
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

## Cite, reuse

See [`CITATION.cff`](CITATION.cff). Code and proofs: MIT. Paper, texts and pictures: CC BY 4.0.
