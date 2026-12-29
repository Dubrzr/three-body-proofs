[All the results](../../README.md) | **XVI. A hair's breadth from the crash** | [web page](https://dubrzr.github.io/three-body-proofs/results/16-next-to-a-triple-collision/)

# XVI. A hair's breadth from the crash

**Three equal stars are released without velocity, from a start which makes them all fall together at one point. Release them a tiny bit to the side: they miss each other and fly on. At their next alignment, and at the one after, and at the hundredth, the triangle is still tiny: as small as one likes, if the start was close enough.**

**Read the paper: [Answers to seven questions on brake orbits](../15-seven-questions/paper/seven-questions.pdf)** (7 pages).

## Statement

The three masses are equal. A motion p starts at rest from a triangle which is not flat, has exactly k alignments, then ends in a triple collision.

For every whole number j greater than k, and every size e, there is a distance d such that: if a motion s also starts at rest, at a distance less than d from the start of p, and has no collision before its j-th alignment, then the triangle at this j-th alignment has a perimeter less than e.

Such motions p exist: the simplest one is the equilateral triangle, which shrinks without any alignment (k = 0). So all the starts near the equilateral triangle have a tiny first alignment, a tiny second one, and so on.

## The question

On 18 December 2026, Hristov, Hristova, Montgomery and Trettel asked seven questions about *brake orbits*, the motions which start at rest (*Surveying three-body brake orbits*, [arXiv:2612.31057](https://arxiv.org/abs/2612.31057)). The seventh one is about the map which sends a start to the k-th alignment of its motion. This map has holes: the starts which end in a triple collision before that. If one fills each hole with the only natural value, a triangle of size zero, is the map continuous there? Pictures suggested that it is.

The answer is **yes, for three equal masses**. The table of the seven questions is in the folder of [result XV](../15-seven-questions).

## What was known

- For the first alignment, near the equilateral triangle, it is a theorem of Moeckel, Montgomery and Venturelli (*From brake to syzygy*, [2012](https://arxiv.org/abs/1109.1089)).
- What is new, as far as we know: the later alignments, and all the other starts which end in a triple collision.

## How it works

1. **Before.** As long as the time stays a little before the collision, the motion s follows p, and it has the same k alignments. At that moment the triangle is already tiny, and Coq proves that it is almost equilateral.
2. **Through the hole.** Then the three stars rush at each other and miss. Nobody can say how they come out: it depends on the way they missed. But all the ways out form a single family, a thin tube of motions around the ones which leave an exact collision. Coq computes the whole tube, in 42 pieces, with whole numbers and an error bar on each of them. It checks that none of these motions comes out as an equilateral triangle which grows. This is the only case which would break the continuity, because such a triangle can grow without ever being aligned.
3. **After.** Once this case is excluded, the triangle cannot grow too much between two alignments: at most by a fixed factor. The factor of the proof is very generous, about 10^15. It does not matter: the triangle comes out of the hole as small as one likes, and a fixed factor, used j times, cannot change that.

## Status

| | |
|---|---|
| Checked by Coq | yes: `question_7` in [`coq/Question7.v`](coq/Question7.v). Some [altered inputs](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [XV](../15-seven-questions): the engine which solves the equations with error bars ([the whole picture](../../README.md#how-the-proofs-rest-on-one-another)) |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/Statement7.v`](coq/Statement7.v): the definitions (Newton's law, rest, alignment, triple collision). It fits on one page.
- [`coq/Question7.v`](coq/Question7.v): the theorem, the example of the equilateral triangle, and what follows near it.
- `coq/T7_00.v` to `coq/T7_41.v`: the computation of the tube, in 42 pieces. The other files are the rest of the proof.

```
bash coq/verify.sh -j 4     # about an hour with four cores
```

## Limits

- The three masses are equal.
- The motion s must have no collision of two bodies before the alignment in question. The article also follows the motions which do have one, by letting the two bodies bounce. If such a bounce is counted as two alignments, the same conclusion follows by continuity, but this last step is not checked by Coq.
- The pictures of the article also suggest that the map has a derivative at these points. This is not treated here.
- The theorem says "as small as one likes". It gives no useful number for the distance d.
