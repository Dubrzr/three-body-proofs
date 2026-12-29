[All the results](../../README.md) | **XI. Every braid exists** | [web page](https://dubrzr.github.io/three-body-proofs/results/11-every-braid/)

# XI. Every braid exists

**Three bodies in the plane draw a braid in space-time. Pick any braid with three strands: three equal masses can draw it, and then draw it again for ever.**

**Read the paper: [Every braid on three strands is drawn by a periodic solution of the three-body problem with equal masses](paper/braids.pdf)** (4 pages).

## Statement

Three equal masses move in the plane under Newton's law, without collision.

- **Up to rotation, at zero angular momentum.** Every reduced syzygy word and every compatible exchange of the three bodies are realized by a motion that repeats itself up to a rotation. In other words, every conjugacy class of the braid group B3 modulo its centre, that is of PSL(2, Z), is realized. Result [X](../10-every-family) is the case without exchange.
- **Without any rotation left.** Every conjugacy class of B3 itself, full twists included, is the braid of a truly periodic solution, with energy −1 and an angular momentum smaller than 10⁻³⁰. After the time P, every body is exactly where one of the bodies was.

When the exchange is a cycle of length 3, the three bodies follow one and the same closed curve, with equal time lags. So every braid with three strands whose closure is a knot is drawn by a *simple choreography*.

## What was known

- Montgomery (1998) realized almost all braid types, up to a rotation, for strong-force potentials, not for Newton's.
- Moeckel and Montgomery (2015) realized all *relative* braid types, up to rotation, for small nonzero angular momentum.
- Open Question 3.1 in the [public draft](https://www.crm.cat/wp-content/uploads/2022/06/bookQ-copy.pdf) of Montgomery's *Four Open Questions for the N-Body Problem* asks whether every braid type on N strands is realized by a periodic solution. For three bodies he calls it "almost solved" (chapter 3, section 7): the result of 2015 counts braids modulo full twists, and he expects all the others to exist, but the overall rotation had not been tracked. The second statement above does it for three equal masses.
- Kajihara, Kin and Shibayama ([2025](https://arxiv.org/abs/2505.01867), Question 5.1) ask whether every braid with a cyclic permutation is drawn by a simple choreography. For three equal masses, the answer is yes. They also studied the braids of known families of periodic solutions ([2022](https://arxiv.org/abs/2204.01420)).

## How it works

1. **A figure that exchanges the places.** The five pieces used are the merry-go-round, the stop and the two mirror figures of result X, and one more figure K, the choreography of result VI. Followed by the stop, it comes back to the merry-go-round with two bodies exchanged. Together they generate the whole group (Z2*Z2*Z2)⋊S3.
2. **A little rotation.** All the pieces survive when the angular momentum J is tiny. During one lap of the merry-go-round, the triangle then turns by an angle of about 15.65 J. It is not zero, and that is all we need.
3. **As many laps as needed.** Insert m laps, a stop, m laps and a stop: the word does not change, since the stop undoes everything. But the total rotation, which depends continuously on J, now covers an interval as long as we like. So it takes every value 2πk, and each of them gives a periodic solution with its own number of full twists.

## Status

| | |
|---|---|
| Checked by Coq | yes: `all_braid_types` in `coq/AllBraids.v` and `all_braids` in `coq/EveryBraid.v`, from Newton's equations and without any admitted step. Twelve [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [X](../10-every-family): the whole proof of X, to which exchanges of places are added ([the whole picture](../../README.md#how-the-proofs-rest-on-one-another)) |
| Done by hand | the dictionary between braids and syzygy words, written at the top of `coq/EveryBraid.v`; another instance of Claude tested it on 60,000 random loops |
| Reviewed by another instance of Claude | yes, on 25 December 2026: the statement is right; its remarks on the text were taken into account |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`paper/braids.pdf`](paper/braids.pdf): the statements and the proof, 4 pages.
- [`coq/AllBraids.v`](coq/AllBraids.v): the first statement, `all_braid_types`.
- [`coq/EveryBraid.v`](coq/EveryBraid.v): the second statement, `all_braids`. Its definitions are there and in the two files `AllFamilies.v` and `AllBraids.v`.
- The other files are the proof. They need those of result X, in [`../10-every-family/coq`](../10-every-family/coq).

```
bash coq/verify.sh -j 4     # after ../10-every-family/coq ; several hours
```

## Limits

The masses are equal. In the second statement the angular momentum is only bounded, it cannot be chosen in advance. The motions are extremely unstable and very long. For the first statement they have thousands of syzygies. For the second one, the proof keeps the angular momentum so small that they generally need more than 10³⁰. This is a feature of the proof: in floating point, larger values work, and two examples closed up after 762 and 2,150 syzygies.
