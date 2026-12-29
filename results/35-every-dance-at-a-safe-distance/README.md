[All the results](../../README.md) | **XXXV. Every dance, without ever grazing** | [web page](https://dubrzr.github.io/three-body-proofs/results/35-every-dance-at-a-safe-distance/)

# XXXV. Every dance, without ever grazing

**Result [X](../10-every-family) says that three equal stars can dance every dance. But do some dances force the stars to graze one another, closer and closer as the dance becomes more complicated? No. A smallest distance, a largest distance and a smallest speed can be fixed beforehand, the same for all the dances, and every dance can be danced within these limits.**

## Statement

Three equal masses in the plane (masses 1, G = 1), zero angular momentum, energy −1.

There are three positive numbers d, D and c with the following property.

1. For every word u of even length in the letters 1, 2, 3, there is a motion, periodic up to a rotation, whose syzygies over one period write a word that becomes u when equal neighbours are erased, and which respects the limits at all times: each of the three distances is between d and D, and the kinetic energy is at least c.
2. Every infinite sequence of letters is followed by a motion that respects the same limits.

The three numbers come first. They do not depend on the word, however long it is.

**In the language of Montgomery** ([arXiv 2603.18434](https://arxiv.org/abs/2603.18434), Question 3). For the energy −h, the *virial annulus* of thickness k is the set of shapes and sizes for which 2h/(1+k) ≤ U ≤ 2h/(1−k), where U is the sum of the inverses of the distances. Neither a stop nor a collision is possible when k < 1. He asks which motions stay in this region for ever when k grows and, in the discussion which follows the question, whether every topological type of periodic motion could already be there for some fixed k = 1 − ε. For three equal masses, zero angular momentum, and types seen up to a rotation, the answer is yes: one single k < 1 is enough for all of them.

## What was known

- For equal or nearly equal masses and a small angular momentum which is *not* zero, Moeckel and Montgomery ([2015](https://arxiv.org/abs/1412.2263)) realized every class. A motion that has angular momentum cannot stop. We have not found a common smallest distance stated there; it may follow from their construction.
- At zero angular momentum, nothing prevents the three bodies from stopping together. The motions of result X do come near a complete stop again and again, and some of them, for instance those of the words 33, 3333, …, really stop.
- What is new, as far as we know: limits that are common to all the classes, at zero angular momentum.

## The idea of the proof

1. **Four figures.** The motions of result X are made of four figures, always the same, in an order dictated by the word. One of these figures leads to a point where the three stars almost stop, and back. They stop completely when the order of the figures is the same on both sides of this point.
2. **Break the symmetry.** Around each of these near stops, add some laps of the merry-go-round of result X, as many before as after: none the first time, one the second time, two the third time, then none again, and so on. The laps before and after cancel each other in the word, so the dance is unchanged. But now the order of the figures is never the same on both sides of a point, whatever the word: this is a finite check, done by Coq. A motion that stops is its own film played backwards, so it is the same on both sides. So none of these motions ever stops.
3. **From each one to all of them.** Each motion has its own limits. Why should infinitely many motions have common ones? Because what the stars do now depends mostly on the neighbouring figures. The influence of the others fades at each syzygy. So two motions with the same neighbouring figures have almost the same limits, and there are only finitely many possibilities for the neighbouring figures. This is a compactness argument.

## Status

| | |
|---|---|
| Checked by Coq | yes: `every_family_at_a_safe_distance` and `question_3_of_montgomery` in [`coq/SafeDistance.v`](coq/SafeDistance.v). Twenty-six [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [X](../10-every-family): the four figures, the chains of flights and the words ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Second check | a [simulation](numerics/margins.py), without Coq: along the 414 pieces from which all these motions are built, the distances stay between 0.0054 and 4.53. One complete motion was computed, for the word 13, with 2,872 syzygies per period |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/SafeDistance.v`](coq/SafeDistance.v): the two statements. Their definitions are there and in [`AllFamilies.v`](../10-every-family/coq/AllFamilies.v).
- `coq/Blocs38.v`, `coq/Palin38.v`, `coq/Arret38.v`: the new order of the figures, and why there is no stop.
- `coq/Voisin38.v`, `coq/Local38.v`, `coq/Chaines38.v`: neighbouring motions have neighbouring limits. `coq/Eventail38.v`: the compactness argument. `coq/Sur38.v`, `coq/Famille38.v`: everything together.
- `coq/Proche38.v` comes from result [XI](../11-every-braid). The other files need those of result X.
- [`numerics/margins.py`](numerics/margins.py): the simulation.

```
bash coq/verify.sh             # after ../10-every-family/coq/verify.sh ; about one minute
python3 numerics/margins.py    # a few seconds, needs numpy and scipy
```

## Limits

- The masses are equal and the angular momentum is zero. The types are seen up to a rotation of the whole.
- The proof says that the three numbers exist, but it does not compute them. For the distances, the simulation suggests about 0.005 and 4.5. For the near stops, the limit is absurdly small: our rough estimate for the kinetic energy, by linearizing the flow near these points ([`numerics/near_brakes.py`](numerics/near_brakes.py), floating point, not a proof), is 10⁻⁸⁵. So this annulus is extremely close to the full one, and what happens for a thinner annulus is open.
