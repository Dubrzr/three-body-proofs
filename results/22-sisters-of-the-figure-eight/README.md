[All the results](../../README.md) | **XXII. The figure eight has infinitely many sisters** | [web page](https://dubrzr.github.io/three-body-proofs/results/22-sisters-of-the-figure-eight/)

# XXII. The figure eight has infinitely many sisters

**Three equal stars can chase one another for ever on a curve shaped like an 8. This dance has a rare quality: the trio as a whole does not spin, and yet it comes back exactly to its place. Does it have sisters, with the same quality, on other curves? Yes: infinitely many.**

**Read the paper: [The figure eight has infinitely many sisters](paper/sisters-of-the-figure-eight.pdf)** (3 pages).

## Statement

The three masses are equal, the motion takes place in the plane, the angular momentum (the total spin) is exactly zero, and the energy is −1. A **sister of the figure eight** is a motion with two properties of the famous one.

- The three bodies follow one another on one closed curve, a third of the period apart.
- This curve is symmetric with respect to an axis: a sixth of the period later, the triangle is the mirror image of the triangle, with the bodies renamed.

At each alignment, write down the number of the body in the middle. The **type** of a sister is the list of the numbers written during a sixth of the period, once the doubles are erased (two equal neighbours disappear together). For the figure eight, the list is just: 1.

1. **Every list of odd length** made with 1, 2 and 3 is the type of a sister. For each list there are even infinitely many of them: their period is as long as one likes.
2. In particular, infinitely many sisters have **the type of the figure eight itself**. Result [XVIII](../18-only-one-figure-eight) says that the figure eight is the only one which has all the symmetries of the eight, the one in time included, and no additional alignment.
3. The lists 1, 121, 12121, ... are **really different** types: no list can be reached from two of them by erasing doubles.

More generally, take any list and any exchange of the three bodies. If their parities differ (an even list with an odd exchange, or the opposite), there is a motion with zero angular momentum which follows the list, ends in the mirror image of its start with the bodies exchanged, and therefore comes back exactly after twice this time. When the exchange is a cycle, this gives the sisters.

## The question

In the [public draft](https://www.crm.cat/wp-content/uploads/2022/06/bookQ-copy.pdf) of *Four Open Questions for the N-Body Problem*, Richard Montgomery lists more questions at the end of chapter 3. The fifth one asks, for three equal masses and a fixed negative energy, whether there are infinitely many choreographies up to rotation, whether they give infinitely many different sequences of alignments, and whether this is still true when the angular momentum is fixed too.

With the angular momentum fixed at zero, the answer is **yes to the three questions**. The other values of the angular momentum are not treated here.

## What was known

- The figure eight was found on a computer by Moore ([1993](https://doi.org/10.1103/PhysRevLett.70.3675)) and proved by Chenciner and Montgomery ([2000](https://arxiv.org/abs/math/0011268)).
- Other choreographies with zero angular momentum have been computed, without a proof: a first one by Šuvakov ([2014](https://arxiv.org/abs/1312.7002)), three of a really new type by Šuvakov and Shibayama ([2016](https://doi.org/10.1007/s10569-015-9657-9)), then hundreds by Hristov, Hristova, Puzynin, Puzynina, Sharipov and Tukhliev ([2022](https://arxiv.org/abs/2210.00594), [2024](https://indico.jinr.ru/event/3505/contributions/21971)). Result [VIII](../08-2375-catalogue-orbits) proves, with bounded rounding errors but without Coq, that sixteen of them exist.
- With a rotation, infinitely many choreographies were already known: Chenciner and Féjoz ([2009](https://doi.org/10.1134/S1560354709010079)) obtained them from motions in space seen in a rotating frame.
- Kapela and Simó proved that the figure eight is stable in the sense of KAM theory ([2017](https://arxiv.org/abs/1105.3235)). Infinitely many sisters very close to the eight, whose types repeat its own, could probably be deduced from it with classical theorems. We have not seen this written.
- Result [XI](../11-every-braid) draws every braid, but either up to a rotation, or with a tiny angular momentum which cannot be chosen.
- What is new, as far as we know: infinitely many choreographies with zero angular momentum which close up exactly, all the types at once, and the check by a proof assistant.

## How it works

1. **The enemy is the rotation.** Without any total spin, a trio which comes back to the same shape can still have turned, like a cat which falls on its feet. Results X and XI leave this angle free, so their dances generally do not close up.
2. **The mirror cancels it.** Follow a motion by its own mirror image. What the first half has turned to the left, the second half turns to the right. In all, nothing.
3. **A chain which leads to its own reflection.** The proof of result XI contains a few certified passages, which can be put end to end like the pieces of a railway. Here they are put together so that the line starts from a station and ends in the reflection of this station. Then the reflection of the whole line can be added, and the loop is closed.
4. **Only one train.** A chain of passages is followed by one motion only. But the motion, looked at in the mirror one lap later, follows the same chain. So it is the same motion, and this is the symmetry of the statement.
5. **Never too early.** One can add 33 33 33 ... to a list as many times as one likes, since the doubles are erased. This long repetition appears only once per lap. So the motion cannot come back before the end of the lap, and the period is as long as one likes.
6. **Telling the lists apart.** To each list Coq attaches a whole number which does not change when doubles are erased. For the lists 1, 121, 12121, ... these numbers are 2, 10, 26, 50, ...

<details><summary>For specialists</summary>

Let S be the reflection in the horizontal axis. For a word u and a permutation p with opposite parities, the theorem gives a solution q with zero angular momentum and energy −1, defined for all time and without collision, such that q<sub>p(i)</sub>(t + P) = S q<sub>i</sub>(t) for all t, whose syzygy sequence e satisfies e(l + n) = p(e(l)), and such that e(0)...e(n−1) reduces to u (cancellation of equal neighbours, and shift twisted by p). Hence q<sub>p(p(i))</sub>(t + 2P) = q<sub>i</sub>(t). For p = (1 3 2) and u of odd length, q is a simple choreography of period 6P.

The parity is explained by the orientation: each syzygy reverses the orientation of the triangle, a permutation reverses it when it is odd, and a reflection reverses it once. So |u| and p must have opposite parities, and no other case is lost. A choreography with zero angular momentum need not have this symmetry: some of the computed ones have only a centre of symmetry, and they are not covered here.

In the network of results X and XI, each passage is a contraction in a pair of charts, and a chain of passages has exactly one solution. The charts are exchanged by two reversals, whose product is the reflection. If u and p have opposite parities, the chain attached to u and p in result XI ends in the reflected chart. The doubled chain is closed. Shifting its solution by one half and reflecting it gives a solution of the same chain, whence the symmetry.

The words are told apart by the trace of a product of integer matrices: one involution of Z³ for each letter, and a permutation matrix for p. For (12)<sup>k</sup>1 the trace is (2k+1)² + 1.

</details>

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations: [`coq/Sisters.v`](coq/Sisters.v). Fourteen [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [XI](../11-every-braid): the certified passages, put end to end in another way, up to their own reflection ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/Sisters.v`](coq/Sisters.v): the definitions and the four theorems, `mirror_words`, `sisters`, `twins` and `types`. The definitions of a motion, of Newton's law and of the alignments are in `AllFamilies.v`, `AllBraids.v` and `EveryBraid.v` (results X and XI).
- [`numerics/short_sisters.csv`](numerics/short_sisters.csv): the figure eight and eight short sisters, found by an ordinary computer search. [`numerics/short_sisters.py`](numerics/short_sisters.py) integrates them and checks the mirror. They illustrate the result and play no part in the proof.
- `coq/Glisse.v`: the chain followed by its reflection. `coq/ReseauG.v`: the chain for each list. `coq/Periode.v` and `coq/Miroirs22.v`: the period is long.

```
bash coq/verify.sh          # about one minute, after results X and XI (several hours)
```

## Limits

- The masses are equal and the angular momentum is zero.
- The sisters of the theorem are extremely long and unstable: more than twenty thousand alignments in a sixth of the period. They cannot be drawn. The ones which are shown on the [page](https://dubrzr.github.io/three-body-proofs/) are the short ones of the folder `numerics`.
- Nothing is said about the sisters which have a given type and few alignments: they may exist or not.
