[All the results](../../README.md) | **XL. From Big Bang to Big Crunch** | [web page](https://dubrzr.github.io/three-body-proofs/results/40-from-big-bang-to-big-crunch/)

# XL. From Big Bang to Big Crunch

**Three equal stars burst out of one point, all three at the same instant. They dance any finite dance that you choose, without ever touching. Then all three fall back together into one point.**

**Read the paper: [Every reduced syzygy sequence from triple collision to triple collision](paper/bigbang.pdf)** (3 pages).

![Eight short motions which start and end at one point](numerics/short.png)

A dance is what remains of the sequence of alignments (syzygies) once pairs of equal neighbours are erased, as in result [X](../10-every-family).

## Statement

Three equal masses in the plane, without overall rotation (zero angular momentum), with negative energy.

For every finite word u in the letters 1, 2, 3, even the empty word, there is a motion on a finite interval of time (0, T), without any collision in between, such that

- when t tends to 0, and again when t tends to T, the three bodies fall on one point and their triangle becomes equilateral: the three distances tend to 0, and their ratios tend to 1. This is an *equilateral triple collision*, at both ends;
- the three bodies are aligned finitely many times between 0 and T, and the triangle turns over at each alignment, with a non-zero speed. The word written by the body in the middle becomes u when pairs of equal neighbours are erased.

The orientation of the triangle just after the explosion can be chosen too, and there are such motions with as many alignments as one likes.

## The question

It is the last part of Problem 4 in the list of [Albouy, Cabral and Santos](https://arxiv.org/abs/1305.3191) (*Some problems on the classical n-body problem*, 2012), a problem posed by Richard Montgomery. The problem is about zero angular momentum and negative energy, and it has three parts. For three equal masses, here is where they stand:

| Which sequences of alignments can be realized? | Every repeat counts | Pairs of equal neighbours are erased |
|---|---|---|
| Infinite in both directions, without collision | not all: [II](../02-nobody-keeps-the-middle) | all: [X](../10-every-family) |
| Periodic, by a periodic motion | not all: [I](../01-nobody-is-forgotten) | all: [X](../10-every-family) |
| Finite, from one equilateral triple collision to another | open | **all: this result** |

## What was known

- The empty word: in the motion of Lagrange (1772), an equilateral triangle comes out of one point, grows, and falls back, without any alignment.
- Infinitely many other motions begin and end at a triple collision: in the symmetric (isosceles) problem for some masses ([Devaney, 1982](https://doi.org/10.1007/BF01230657)), and in the plane for almost all masses (Moeckel, 1989).
- For three equal masses, [Moeckel and Montgomery](https://arxiv.org/abs/1412.2263) (2015) describe such motions where the same body is in the middle n times in a row, for every large n. Once the pairs are erased, nothing or a single letter remains.
- We searched on 30 December 2026, and found no theorem which prescribes the word between two triple collisions.

## How it works

1. **A zoom that never ends.** Close to the triple collision, the picture is the same at every scale, except for the energy, which counts less and less. So we check one step of the way down, from one size to a size four times smaller, for a whole range of energies at once. This single check is valid for the infinitely many steps which follow.
2. **From the explosion to the merry-go-round.** One path, cut into 134 short flights, goes from the triple collision to the merry-go-round of result X.
3. **The dance.** Around the merry-go-round, the figures of result X write any word: one solves for the word which, with the way in and the way out, leaves exactly u.
4. **The way back.** The equations do not see the direction of time, so the first path can be taken backwards, down to the final collapse.

Each flight sends a small box of motions across the next one. So does each step of the two infinite falls. Exactly one motion goes through the whole chain, which is infinite at both ends, and its triangle becomes equilateral there.

## Status

| | |
|---|---|
| Checked by Coq | yes: `from_big_bang_to_big_crunch`, at the end of [`coq/BigBang.v`](coq/BigBang.v), from Newton's equations. Twelve [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [X](../10-every-family), [XII](../12-from-rest-to-rest): the whole proof of X, with a triple collision at both ends. From XII, the way to find the word which leaves exactly the one that was asked for ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Rests on | [X](../10-every-family): the whole proof of X, with a triple collision at both ends. [XII](../12-from-rest-to-rest): how to find the word which leaves exactly the one that was asked for ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| What must be trusted | Coq 8.18 and its usual axioms: real numbers, classical logic, functional extensionality, machine integers |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/BigBang.v`](coq/BigBang.v): the statement. Its definitions are there and in [`AllFamilies.v`](../10-every-family/coq/AllFamilies.v).
- `coq/DepE.v`, `ArrE.v`, `TrajE.v`, `ContrE.v`, `NormE.v`, `LienE.v`: one step near the triple collision. `coq/VE0.v` to `VE10.v`: the first eleven steps. `coq/VEt.v`: all the following ones at once.
- `coq/Suivi.v`, `Queue.v`, `ChaineG.v`, `Crunch.v`, `Tout.v`: the infinite chain, and why it ends in a triple collision after a finite time.
- `coq/VC0.v` to `VC133.v`, `VA.v`, `AtlasC.v`: the path between the merry-go-round and the triple collision. `coq/MotsC.v`, `Mot.v`: the words.
- [`numerics/`](numerics): short motions of the same kind, for the drawing above and for the web page. They come from an ordinary computation, without error bounds. The proof does not use them.

```
bash coq/verify.sh -j 4    # after ../10-every-family/coq/verify.sh ; about 25 minutes of processor time
```

## Limits

The masses are equal. The theorem speaks of what remains after erasing. It does not say that each word is realized without any repeat: for finite words, that question is open. The motions given by the proof are extremely long and unstable.
