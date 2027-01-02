[All the results](../../README.md) | **X. Every dance exists** | [web page](https://dubrzr.github.io/three-body-proofs/results/10-every-family/)

# X. Every dance exists

**Every free homotopy class of the planar three-body problem with equal masses is realized at zero angular momentum. A computer-assisted proof, checked by Coq (Rocq), of the case left open by Richard Moeckel and Richard Montgomery in 2015.**

![Four pieces of orbit: one lap, the way to rest, and two turning points](paper/pieces.png)

Three equal masses move in the plane under Newton's law of gravitation, without overall rotation (zero angular momentum). Each time the three
bodies are on a line (a *syzygy*, or eclipse), write down the number of the one in the middle. When the same number appears twice in a row, the
two passages can be undone without any collision, so erase them. What remains is the *reduced syzygy sequence* of the motion.

**Theorem.** Take any word of even length in the letters 1, 2, 3 without two equal neighbours (the word is read cyclically), or the empty word.
There is a collision-free motion that repeats itself up to a rotation, and whose syzygy sequence over one period becomes this word after erasing.

In other words, every free homotopy class of loops in the shape sphere minus the three binary collisions is realized by a relative periodic
solution. This last step, from words to homotopy classes, is a classical dictionary and is done by hand in the paper.

For equal masses, this answers Open Problem 1 of Moeckel and Montgomery, *Realizing all reduced syzygy sequences in the planar three-body problem*
([Nonlinearity 28, 2015](https://arxiv.org/abs/1412.2263)), stated as Open Question 3.2 in the
[public draft](https://www.crm.cat/wp-content/uploads/2022/06/bookQ-copy.pdf) of Montgomery's book *Four Open Questions for the N-Body Problem*. It is also a yes, once equal neighbours are erased, to the first two of the three questions of Montgomery's Problem 4 in the list of [Albouy, Cabral and Santos](https://arxiv.org/abs/1305.3191) (2012). Result [XL](../40-from-big-bang-to-big-crunch) answers the third one.

**Going further.** Result [XI](../11-every-braid) treats every braid: the bodies may exchange their places, and nothing is left to rotate. Result [XII](../12-from-rest-to-rest) prescribes the word between two instants of rest. Result [XIII](../13-the-ending) prescribes the word, then the body that leaves for ever. Result [XXX](../30-the-beginning-the-dance-and-the-end) prescribes the body that comes from infinity, the word, and the body that leaves. Result [XXXV](../35-every-dance-at-a-safe-distance) keeps the bodies at a safe distance from one another. Result [XXXVI](../36-every-dance-with-different-masses) treats three different masses. In result [XL](../40-from-big-bang-to-big-crunch), the bodies burst out of one point, dance any finite word, and fall back into one point. Result [XLIII](../43-every-dance-for-all-masses) gives the same answer for all masses, by another road.

**Read the paper: [Every free homotopy class of the planar three-body problem with equal masses is realized at zero angular momentum](paper/paper.pdf)** (6 pages).

**Play with it: [every dance exists](https://dubrzr.github.io/three-body-proofs/en/)**, an interactive page for everyone (also
[in French](https://dubrzr.github.io/three-body-proofs/)). Compose a word on the keypad and watch three bodies dance it, or drop three bodies on
a map of chaos. It also presents the forty-three other results of this repository.

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations to the two theorems: [`coq/AllFamilies.v`](coq/AllFamilies.v). Some [altered inputs](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [IX](../09-dropped-at-rest): the passages through rest: a motion which stops goes back the way it came, so a path can be undone ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Second check | a [plain Python program](numerics/check.py), without Coq, for the word of your choice |
| Reviewed by a specialist | no. A review by a separate AI agent found no error in the theorems; its remarks on the text and the programs were taken into account |
| New | as far as we know: no published answer was found on 24 December 2026 |

The mathematics, the programs, the Coq proof and the texts were produced by Claude (Claude Opus 5.6, Anthropic), in a project started and directed by Julien Dubiel, who publishes them.

This does **not** solve the three-body problem: it gives no formula, the masses are equal (or nearly equal, by an argument made by hand), and the motions are very long and very unstable.

If you find an error, or know an earlier proof, please [open an issue](https://github.com/Dubrzr/three-body-proofs/issues).

## Where to look

| | |
|---|---|
| [`paper/paper.pdf`](paper/paper.pdf) | the statements and the proof |
| [`coq/AllFamilies.v`](coq/AllFamilies.v) | the two theorems in Coq, with every definition: the one file to read if you trust Coq |
| [`coq/`](coq) | the whole Coq proof, 488 files (names and comments are in French, except in `AllFamilies.v`) |
| [`coq/TAMPERING.md`](coq/TAMPERING.md) | altered versions of the proof, all rejected by Coq |
| [`numerics/check.py`](numerics/check.py) | a check in plain Python, without Coq, for the word of your choice |

## Check it yourself

**In a few minutes, with Python** (`numpy` and `scipy`):

```
python3 numerics/check.py 12 --save orbit.csv
python3 numerics/replay.py orbit.csv
```

The first program finds a periodic orbit whose word reduces to 12 and writes it to a file. The second replays the file with nothing but Newton's
law and a standard integrator. Any word of even length in 1, 2, 3 can be given. This is floating point, so it is a check and not a proof.

**With Coq 8.18** (on Ubuntu 24.04: `sudo apt install make coq libcoq-coquelicot libcoq-bignums`):

```
sh coq/verify.sh          # one core
sh coq/verify.sh -j 4     # four cores
```

This takes about four and a half hours of computation in all. It ends with the list of axioms: classical real numbers, functional extensionality,
excluded middle, and 63-bit machine integers. The same check runs on GitHub's machines: see the
[Actions](https://github.com/Dubrzr/three-body-proofs/actions) tab.

## Related work

- R. Moeckel, R. Montgomery, *Realizing all reduced syzygy sequences in the planar three-body problem*, Nonlinearity 28 (2015),
  [arXiv:1412.2263](https://arxiv.org/abs/1412.2263): every class, for small **nonzero** angular momentum.
- R. Montgomery, *The N-body problem, the braid group, and action-minimizing periodic solutions*, Nonlinearity 11 (1998): almost every class, for
  strong-force potentials.
- R. Montgomery, *Four Open Questions for the N-Body Problem*, Cambridge University Press, 2024, chapter 3, "Is every braid realized?".
- A. Chenciner, R. Montgomery, *A remarkable periodic solution of the three-body problem in the case of equal masses*, Annals of Mathematics 152
  (2000): the figure eight, class 123123.

## How to cite

```bibtex
@misc{Dubiel2026,
  author = {Julien Dubiel},
  title  = {Every free homotopy class of the planar three-body problem with equal masses is realized at zero angular momentum},
  year   = {2026},
  note   = {Mathematics, programs and Coq proof produced by Claude (Anthropic). Preliminary version, not peer reviewed},
  url    = {https://github.com/Dubrzr/three-body-proofs}
}
```

**Keywords:** three-body problem, n-body problem, celestial mechanics, zero angular momentum, periodic orbits, relative periodic solutions, syzygy
sequences, eclipse sequences, free homotopy classes, shape sphere, braids, brake orbits, symbolic dynamics, computer-assisted proof, interval
arithmetic, formal proof, Coq, Rocq, Coquelicot. MSC 2020: 70F07, 37B10, 37C27, 65G20, 68V15.

## Licence

Code and proofs: MIT (see [`LICENSE`](../../LICENSE)). Paper and figure: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
