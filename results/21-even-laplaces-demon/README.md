[All the results](../../README.md) | **XXI. Even Laplace's demon cannot tell** | [web page](https://dubrzr.github.io/three-body-proofs/results/21-even-laplaces-demon/)

# XXI. Even Laplace's demon cannot tell

**Will one of the three stars leave one day, for ever? For two stars, a formula answers. For three equal stars, no method answers in every case, not even an ideal machine which computes with infinitely many digits and can watch the exact motion at any time.**

In 1814, Laplace imagined an intelligence which knows the exact position and the exact velocity of everything. Nothing would be uncertain for it, neither the past nor the future. Let us give this intelligence to three stars, and ask it one question which has to be answered in a finite time.

## Statement

The machine is an ideal one:

- it is given the exact positions and the exact velocities of three stars of mass 1, at the time 0;
- it computes with real numbers, each one with all its digits. It adds, subtracts, multiplies, divides and compares. It can also use the exponential, the logarithm, the sine, the square root, the absolute value, and any function which is analytic except at a finite number of points;
- it has a perfect simulator: it can ask for the exact position and the exact velocity of each star at any time, as often as it likes;
- its program may be infinite, and may contain as many real numbers as one likes.

We ask it: **will one of the stars leave for ever?** It answers yes, or no, or it goes on computing for ever without any answer.

> **If the machine is never wrong, there is a start from which the three stars stay together for ever, and for which the machine never answers.**

There are even uncountably many such starts. They can be found among starts with the same three positions, the same energy (−1/16) and the same angular momentum (1): only the velocities change. And the machine fails in the same way for every other question whose answer is yes when a star leaves and keeps some speed, and no when the three stars stay together. For instance: will the distances stay bounded?

## What it means, and what it does not mean

- **The machine knows everything about the present, and it can look at any moment of the future.** What it cannot do is look at the whole future in a finite time.
- **A deadline makes the question easy.** Will the third star be higher than 1000 at the time one million? The machine answers in four steps ([`coq/Usual.v`](coq/Usual.v), `deadline_ok`).
- **It is the answer "no" which escapes.** When a star leaves with some speed, a patient observer ends up seeing it. When no star ever leaves, no machine can make sure of it in every case.
- **With two stars there is no such obstacle.** The sign of the energy tells whether they part.
- **The starts without answer may be very rare.** Nothing is said about how many starts are concerned, in the sense of probability. A machine may well answer for almost every start.
- **This is not about computers.** A computer handles numbers with finitely many digits. For three bodies whose starts are given by fractions, whether the question can be decided is open, as far as we know.

## What was known

- Blum and Smale proved in 1993 that no machine computing with real numbers can decide which points belong to the Mandelbrot set ([a survey by Lenore Blum](https://www.ams.org/notices/200409/fea-blum.pdf)). The present result is the same kind of theorem for three bodies, with a stronger machine.
- [Moore](https://doi.org/10.1103/PhysRevLett.64.2354) (1990) built simple mechanical systems which are as unpredictable as a computer program, and conjectured that natural ones, such as three bodies, often are too. [Schiff and Siegelmann](https://u.cs.biu.ac.il/~schiff/Papers/prepap10.pdf) (1995) compared the escape of a body, in the isosceles problem in the plane, with questions about Turing machines. They give arguments, and no theorem about machines which compute with real numbers.
- [Parker](https://philsci-archive.pitt.edu/13175) (2003) introduced another notion, which neglects the sets of measure zero. For this notion, the known stable motions of planetary systems (the tori of KAM theory) form a set which cannot be decided. We only read the abstract.
- [Doron-Arad and Mossel](https://arxiv.org/abs/2612.22767) proved in December 2026 that it is hard for an ordinary computer to predict where three bodies are at a given time (the problem is PSPACE-hard). Their result is about the time that a computation takes. This one is about a question which stays without answer, whatever the time. Neither implies the other.
- [Miranda and Ramos](https://arxiv.org/abs/2512.19156) (2025-2026) proved that a billiard ball can carry out any computation. They suggest, without a proof, that questions of escape and stability for planets may meet the same limits, and ask [how many bodies](https://www.crm.cat/a-single-ball-on-a-fixed-table-can-compute-eva-miranda-and-isaac-ramos-prove-that-two-dimensional-billiards-are-turing-complete/) gravitation needs in order to compute. This is still open. Here the stars do not compute anything: the difficulty comes from the infinitely many digits of the start.
- [OpenAI](https://github.com/openai/math/blob/main/preprints/Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity-December-29-2026/paper.pdf) released a preprint on 31 December 2026 about gravitation and computation. Six bodies or more start at random. The probability that their motion still exists at a given time is then a *halting probability*, so no algorithm can compute it. With five bodies or fewer this probability is 1. Their result is about probabilities and needs six bodies. This one is about single starts, with three bodies. Neither implies the other. Theirs is checked by the proof assistant Lean, according to its authors. No specialist has reviewed it yet, as far as we know.
- What is new here, as far as we know: the theorem for three bodies, for three equal masses, with a machine which owns a perfect simulator, and a complete check by a proof assistant. Once the motions of result [XX](../20-any-past-any-future) are known, the idea is short, and a specialist may find it natural.

## How it works

1. **A tree of starts.** Result XX takes a small arc of starts. The third star goes away, comes back, goes away again. At each departure, one can choose between two durations. Each list of choices gives a small interval of the arc, two different lists give two intervals which do not meet, and each interval contains a start from which the third star leaves for ever.
2. **An endless branch.** Choose for ever, and the intervals shrink around a start from which the three stars stay together for ever, because the two durations are bounded.
3. **Inside a small interval, the machine always does the same thing.** Every number that it handles is an analytic function of the start, even the ones given by the simulator. Such a function is zero everywhere, or at finitely many points only. So one can choose a branch which avoids these points, and there the comparisons made by the machine always give the same result.
4. **So it cannot answer.** If it answered on this interval, it would give the same answer to a start from which a star leaves and to a start from which the three stars stay together. One of the two answers would be wrong. So it does not answer yet. Go to a smaller branch, and start again with its next step, for ever. The start which is at the end of this branch never gets an answer.

<details><summary>For specialists</summary>

The machine contains the one of Blum, Shub and Smale over the real numbers, with a set of states which may be infinite (so it covers the indirect addressing and the infinite tape), analytic functions as extra operations, and an oracle (i, t) ↦ (q_i(t), q̇_i(t)) for the motion which starts from the input. For such a machine, the set of inputs on a given computation path, along an analytic arc, is a countable union of intervals and points.

- **Arc.** At the height z = −142 of the isosceles problem of result XX, r = r₀ − δ is fixed and r′ runs over [p₀ − P, p₀ + P]. The energy fixes z′ > 0. The circle r′²/2 + z′²/6 = constant is parametrized by rational functions, so the 18 coordinates of the start are rational functions of one parameter s in [0, 1].
- **Tree.** For each n ≥ N₀ and each path which joins the two edges of the window, there is a sub-interval of the path on which the first absence makes n turns, and whose returns join the two edges again. The first return time is unique, so two different n give disjoint intervals. The end of each interval which lies on the edge r′ = p₀ + P escapes with a positive energy. We use only N₀ and N₀ + 1, so an infinite branch gives a bounded motion. No hyperbolicity is needed: between two different infinite branches there is an escaping start, and this is all we use.
- **Analyticity.** The position at the time t(s), for an analytic function t of the parameter, is analytic in s. This is proved from Newton's equations written as a polynomial system in 8 variables: the Taylor coefficients in time are bounded by those of a majorant system, uniformly for power series in s, and one goes from the time 0 to the time t(s) in finitely many steps.
- **Diagonal argument.** At the stage k, the first k steps of the machine are the same on a whole rational neighbourhood of a node of the tree. No axiom of choice is used: the intervals are chosen among those with rational ends.

</details>

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations: [`coq/NoMethod.v`](coq/NoMethod.v). Some [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [XX](../20-any-past-any-future): the tree of starts: a star goes away and comes back, and one chooses how long each time ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Second check | the statement was tested on machines: [`coq/Usual.v`](coq/Usual.v) proves that the usual functions are allowed, and that the machine answers correctly when the question has a deadline |
| Reviewed by a specialist | no |
| New | yes for three bodies, as far as we know; the idea is known for other sets |

## Files

- [`coq/Machine.v`](coq/Machine.v): the statement, with the machine and every definition. The motions are defined in [`Fates.v`](../20-any-past-any-future/coq/Fates.v) of result XX.
- [`coq/NoMethod.v`](coq/NoMethod.v): the theorems, `no_method` and its stronger form `no_method_s`.
- `coq/Cheminf.v`, `coq/Arbre.v`, `coq/Arc.v`: the tree of starts, and the arc. `coq/Rat.v`, `coq/Outils2.v`: rational functions, compactness without choice.
- `coq/Serie.v`, `coq/Ana.v`, `coq/Flotana.v`, `coq/Temps.v`: power series, analytic functions on a segment, and the analytic dependence of the motion on the start.
- `coq/Boucle.v`: the machine, step by step.

```
bash ../20-any-past-any-future/coq/verify.sh   # first, about ten minutes
bash coq/verify.sh                             # then, about one minute
```

## Limits

- Three equal masses, starts in the isosceles family of result XX, one energy and one angular momentum. A machine which would have to answer for other starts only is not covered.
- The motions without answer are bounded, but the third star climbs above 1.1 million at each absence.
- The inputs are real numbers. Nothing is proved about starts given by finitely many digits.
