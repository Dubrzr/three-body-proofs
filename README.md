# Three bodies, one AI, twenty-seven results

**English** | [Français](README.fr.md)

[![Three bodies on their orbit, and the sequence of numbers that they write](page/preview.jpg)](https://dubrzr.github.io/three-body-proofs/en/)

**Three bodies of equal mass attract each other. Does every dance that one can imagine really exist?** The mathematician Richard Montgomery has been asking this for more than twenty years. This repository holds twenty-seven results on this question and its neighbours, with their proofs. These proofs were found by an AI, Claude, in December 2026.

| You are curious | You are a mathematician |
|---|---|
| [Play with the three bodies](https://dubrzr.github.io/three-body-proofs/en/) | [The paper, 6 pages](results/10-every-family/paper/paper.pdf) |
| [The twenty-seven results](#the-results), one sentence each | [The statement in Coq](results/10-every-family/coq/AllFamilies.v), with every definition |
| [What is sure, and what is not](#before-you-believe-it) | [The folder of the main result](results/10-every-family) |
| | [Report an error](https://github.com/Dubrzr/three-body-proofs/issues) |

## The results

When three bodies are on a line, one of them is in the middle. Write down its number each time and you get a sequence: 3, 1, 2, 3, 2… Almost everything below is about these sequences, for three equal masses without overall rotation (zero angular momentum).

| | In one sentence | Checked by | Level |
|---|---|---|---|
| [X](results/10-every-family) | **Every family exists.** Compose a sequence, three bodies can dance it. | Coq | 5 |
| [III](results/03-a-refuted-conjecture) | A dance that was thought to be impossible exists. | Coq | 4 |
| [VI](results/06-any-list-of-numbers) | Dictate any list of numbers, a motion recites it. | Coq | 4 |
| [VII](results/07-ever-farther-and-back) | A body can leave farther and farther, and always come back. | validated numerics | 4 |
| [XI](results/11-every-braid) | **Every braid exists.** In space-time, three bodies can draw any braid with three strands, and come back exactly. | Coq | 4 |
| [XXVI](results/26-any-triangle-in-almost-any-triangle-out) | **Any triangle in, almost any triangle out.** Three stars, of any masses, come from infinity, in a plane, drawing any triangle. They can leave drawing almost any other triangle: they graze one another, two by two. Two encounters are enough when the masses are comparable. When one star is light, it plays ping-pong between the two others. It answers a question of 2020, and the main part of another one. | Coq | 5 |
| [XXVIII](results/28-the-same-triangle-turned-as-you-like) | **The same triangle, turned as you like.** Three stars, of any masses, come from infinity, in a plane, drawing any triangle. Choose an angle, any angle. They can leave drawing the same triangle, turned by this angle, as closely as one likes. Until now, for any triangle, this was known only for forces stronger than Newton's. | Coq | 4 |
| [XXVII](results/27-three-stars-count-the-digits-of-pi) | **Three stars count the digits of pi.** A light star goes back and forth between two big ones. The greatest number of crossings during their meeting is 3, 31, 314, 3141... according to its weight. Behind this game there is a law, for any number of stars: during a meeting, the shape of the group changes by less than half a turn. | Coq | 4 |
| [XVIII](results/18-only-one-figure-eight) | **Only one figure eight.** The famous dance on a curve shaped like an 8, proved to exist in 2000, is unique: for each period, there is exactly one. | Coq | 4 |
| [XXII](results/22-sisters-of-the-figure-eight) | **The figure eight has infinitely many sisters.** Three equal stars can follow one another for ever on one closed curve, while the trio as a whole does not spin at all. The figure eight is one of these dances. There are infinitely many others, with every list of alignments of odd length. | Coq | 4 |
| [XIII](results/13-the-ending) | **For some starts, the ending cannot be foretold.** However close one looks, each of the three bodies can be the one that is expelled. | Coq | 4 |
| [XXV](results/25-any-shape-in-any-shape-out) | **Any shape in, any shape out.** Three stars come from infinity drawing a triangle, meet, and go away for ever drawing another one. Choose the two triangles: if they have two equal sides, and if the third star is not heavier than its two twin companions, there is always a way to aim. | Coq | 4 |
| [XXIII](results/23-a-visitor-that-leaves-no-trace) | **A visitor that leaves no trace.** Two twin stars turn on a perfect circle, and a third one dives through the middle. Can it go away and leave them on exactly the same circle? If it passes twice, yes, for well-chosen masses. If it passes only once, never. It answers a question asked in March 2026. | Coq | 3 |
| [XXI](results/21-even-laplaces-demon) | **Even Laplace's demon cannot tell.** Will one of three equal stars leave for ever? No method can answer in every case, not even a machine which computes with all the digits and can watch the exact motion at any time. | Coq | 3 |
| [XX](results/20-any-past-any-future) | **Any past, any future.** When three equal stars cannot all fly apart, four fates are possible, and the same four pasts. In space, all the sixteen histories exist. | Coq | 3 |
| [XV](results/15-seven-questions) | **Released from rest, and stable.** Three stars of masses 8, 12 and 15, dropped without velocity, come back to rest for ever, without collision, and to first order no small disturbance grows exponentially. It answers one of seven questions asked on 18 December 2026. | Coq | 3 |
| [XVI](results/16-next-to-a-triple-collision) | **Next to a triple collision.** Some starts at rest make three equal stars fall together at one point. Start just next to one of them: at the next alignment, at the one after, at every later one, the triangle is as small as one likes. It answers another of the seven questions. | Coq | 3 |
| [XVII](results/17-the-longest-wait) | **The longest wait.** Between two alignments, three equal stars never make you wait longer than a limit, which depends only on their energy. The equilateral triangle reaches it, so it is the best possible one. | Coq | 3 |
| [I](results/01-nobody-is-forgotten) | None of the three can avoid the middle for ever. | Coq | 3 |
| [IX](results/09-dropped-at-rest) | Dropped at rest, they can dance, stop together and start again, in infinitely many ways. | Coq | 3 |
| [XII](results/12-from-rest-to-rest) | Dropped at rest, they can dance any family that one chooses, then stop together. | Coq | 3 |
| [II](results/02-nobody-keeps-the-middle) | None can keep the middle for itself, except perhaps the lightest. | Coq | 2 |
| [XXIV](results/24-a-group-must-breathe) | **A group which stays together must breathe.** Any number of stars which stay together for ever cannot always be close to one another, nor always far apart: they must cross an exact border between the two. It answers another question of March 2026, in three lines. | Coq | 2 |
| [XIX](results/19-the-pythagorean-problem) | **The Pythagorean problem.** Three bodies of masses 3, 4 and 5 are dropped from the corners of a right triangle, a challenge that dates from 1893. The lightest one leaves for ever, and no two bodies ever touch. Three other people proved it a little earlier, in December 2026. Here it is checked by a proof assistant. | Coq | 2 |
| [V](results/05-nine-more-families) | Nine short dances whose existence is now certain. | validated numerics | 2 |
| [VIII](results/08-2375-catalogue-orbits) | 2,375 dances found by computers do exist. | validated numerics | 2 |
| [IV](results/04-a-light-body-can-be-forgotten) | A body half as heavy as the others can avoid the middle for ever. | Coq | 1 |

Levels go from 1 to 6, where 6 would deserve a prize. They are the AI's own opinion, not that of a specialist. Number XIV is in preparation.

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
| **Hsiang, 1996, then Montgomery** | **Does every family (free homotopy class) exist?** | **Yes for three equal masses: [X](results/10-every-family).** With a small rotation, Moeckel and Montgomery had proved it [in 2014](https://arxiv.org/abs/1412.2263). Open for very different masses. |
| Chenciner and Montgomery, 2000 | Is there only one figure eight? | Yes: [XVIII](results/18-only-one-figure-eight), among all the motions with its symmetries and no extra alignment. It was still [an open problem](https://msp.org/pjm/2005/219-2/pjm-v219-n2-p05-s.pdf) in 2005. In December 2026, Stavriianov settled the case of the motions which [minimise the action](https://arxiv.org/abs/2612.12537). |
| Montgomery, 2007, then Tsygvintsev, 2023 | Alignments always come. After how long, at most? | The best possible time, for three equal masses: [XVII](results/17-the-longest-wait). For all masses, Tsygvintsev gave [a first bound](https://arxiv.org/abs/2211.02512). |
| Montgomery, 2012 | Does every sequence of alignments exist, repeats included? | No, whatever the masses: [II](results/02-nobody-keeps-the-middle). |
| Montgomery, about 2015 | Are the families called tight binaries impossible, for equal masses? | No: [III](results/03-a-refuted-conjecture). |
| Montgomery, 2024 | Does every braid with three strands exist? | Yes, for three equal masses: [XI](results/11-every-braid). |
| Montgomery, 2024 | At a fixed energy, do three equal masses have infinitely many choreographies? Do they follow infinitely many different sequences of alignments? Even if the spin is fixed too? | Yes to the three questions, when there is no spin at all: [XXII](results/22-sisters-of-the-figure-eight). |
| Montgomery, 2024 | Without any spin, is there a periodic motion in the family where all the alignments cancel? And a family which cannot do without repeats? | Yes and yes, for three equal masses. Some motions released from rest go back the way they came, so everything cancels ([IX](results/09-dropped-at-rest)). And the family 12 cannot do without a 3, which must then be repeated ([I](results/01-nobody-is-forgotten)). How many repeats a family may need is open. |
| Duignan, Moeckel, Montgomery and Yu, 2020, then Montgomery, 2024 | Three bodies come from infinity drawing a triangle, and go back to infinity drawing another one. Once the first is chosen, [which ones can the second be](https://arxiv.org/abs/1910.05871)? | All of them, for isosceles triangles and motions which stay symmetric, when the third body is not heavier than its two twins: [XXV](results/25-any-shape-in-any-shape-out). Almost all of them (an open and dense set), for any three masses, if one does not ask in which direction the last triangle points: [XXVI](results/26-any-triangle-in-almost-any-triangle-out). When the two triangles have the same shape, the direction can be chosen too, as closely as one likes: [XXVIII](results/28-the-same-triangle-turned-as-you-like). For two different shapes, the direction is open. Moeckel studied the case without rotation [in February 2026](https://arxiv.org/abs/2602.17506). |
| Maderna and Venturelli, 2020 | Can three equal masses, in a plane, come from an equilateral triangle [and leave on a straight line](https://arxiv.org/abs/1908.09252)? | Yes: [XXVI](results/26-any-triangle-in-almost-any-triangle-out). In space too: [XXV](results/25-any-shape-in-any-shape-out). |
| Montgomery, March 2026 | A third star passes through a pair which turns on a circle. [Can the pair be on the same circle](https://arxiv.org/abs/2603.18434) long before and long after? | Yes, for every radius, if the visitor passes twice and has a well-chosen mass. Never, if it passes only once: [XXIII](results/23-a-visitor-that-leaves-no-trace). He also asks whether the potential can stay above a given bound all the time: this part is open. |
| Montgomery, March 2026 | Does every bounded motion [cross the border](https://arxiv.org/abs/2603.18434) where the potential is twice the energy, in absolute value? | Yes, for any number of bodies, unless it stays on the border for ever: [XXIV](results/24-a-group-must-breathe). The proof takes three lines. |
| Hristov, Hristova, Montgomery and Trettel, 2026 | [Seven questions](results/15-seven-questions) about motions released from rest | Four have an answer here, for the masses given ([IX](results/09-dropped-at-rest), [XV](results/15-seven-questions), [XVI](results/16-next-to-a-triple-collision)). The three others are open. |

The same list, [drawn as a road](https://dubrzr.github.io/three-body-proofs/en/#chemin).

## Before you believe it

- **Everything was made by an AI.** The mathematics, the programs, the proofs and these texts come from Claude (Claude Opus 5.6, Anthropic), at the request of Julien Dubiel, who publishes them.
- **Twenty-four results out of twenty-seven are checked by Coq**, a program that refuses the slightest gap in a proof, starting from Newton's equations. The three others are computations in which every rounding error is bounded.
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

The same checks run again each time a proof changes: see the [Actions](https://github.com/Dubrzr/three-body-proofs/actions) tab. Results V, VII and VIII are not in this table, because they rest on certified computations and not on Coq.


## Cite, reuse

See [`CITATION.cff`](CITATION.cff). Code and proofs: MIT. Paper, texts and pictures: CC BY 4.0.
