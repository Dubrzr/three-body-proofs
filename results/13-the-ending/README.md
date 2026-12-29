[All the results](../../README.md) | **XIII. An ending that cannot be guessed** | [web page](https://dubrzr.github.io/three-body-proofs/results/13-the-ending/)

# XIII. An ending that cannot be guessed

**Three motionless bodies are released. Often one of them ends up expelled for ever. Which one? For some starts, no measurement of the triangle, however precise, can tell.**

## Statement

Three equal masses in the plane, released without velocity. A body is *expelled* from the time T on if the two others stay within distance 1 of each other for ever, while it goes away from both at least like 6 + 1.1 (t − T) (the gravitational constant and the masses are 1).

1. **Any dance, then any ending.** Take a finite word u in the letters 1, 2, 3 and one of the three bodies. There is a collision-free motion, released from rest, whose first syzygies write a word that becomes u once pairs of equal neighbours are erased, and which then expels the chosen body. The orientation of the first triangle can be chosen too.
2. **No precision is enough.** Take an infinite sequence u of letters. There is a collision-free motion, released from rest, which follows u for ever and stays bounded: nobody leaves. Arbitrarily close to its first triangle there are triangles from which body 1 is expelled, others from which it is body 2, and others from which it is body 3. All these motions have energy −1, and the bound is the same for all sequences.

There is such a triangle for every infinite sequence. However close to it one looks, the three endings are all there, and at the centre nobody leaves.

Result [XXX](../30-the-beginning-the-dance-and-the-end) goes further: the three bodies do not start from rest any more. One of them comes from infinity, and it can be chosen too.

## What was known

- Escapes have been understood since Chazy (1922), and there are criteria that guarantee them.
- In simulations, the regions of starts that lead to each ending have fractal borders (Boyd and McMillan, [1993](https://pubmed.ncbi.nlm.nih.gov/12780057/); Trani and others, [2024](https://arxiv.org/abs/2403.03247)). This is what one expects from chaos.
- Results [IX](../09-dropped-at-rest) to [XII](../12-from-rest-to-rest) give the motions that never end. They say nothing about escapes.
- We know of no earlier proof that the three endings meet around a start, for three equal masses released from rest.

## How it works

1. **A way out.** From the merry-go-round of result X there is a path of 143 flights: seven turns, then a close meeting that throws one body away. At its end the body is far enough and fast enough: a criterion, proved from Newton's equations, says that it never comes back.
2. **The dance decides who leaves.** The path always throws the body that holds a given place. The figures danced before exchange the places. So one can solve for the tour that writes u and puts the chosen body in that place.
3. **Same long beginning, nearly the same triangle.** Follow an endless dance for n turns, then take the way out. When n grows, the first triangles converge to that of the endless dance, whatever the ending.

## Status

| | |
|---|---|
| Checked by Coq | yes: `every_word_and_every_ending` and `the_ending_cannot_be_foretold` in `coq/EveryEnding.v`. Ten [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [XI](../11-every-braid), [XII](../12-from-rest-to-rest): the dances of X, the exchanges of places of XI, the stops of XII, to which a way out is added ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/EveryEnding.v`](coq/EveryEnding.v): the two statements. Their definitions are there, in [`EveryBrake.v`](../12-from-rest-to-rest/coq/EveryBrake.v) and in [`AllFamilies.v`](../10-every-family/coq/AllFamilies.v).
- [`coq/Evade14.v`](coq/Evade14.v): the escape criterion.
- The other files are the rest of the proof. They need those of results X, XI and XII.

```
bash coq/verify.sh -j 4     # after the verify.sh of results X, XI and XII ; about one hour of computation, shared between the cores
```

## Limits

- The masses are equal.
- The theorem says that such starts exist, one for every infinite sequence. It does not say how common they are. Many other starts have an ending that is easy to foretell.
- The motions given by the proof are extremely unstable, and they have hundreds of syzygies before the escape.
