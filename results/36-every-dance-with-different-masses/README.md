[All the results](../../README.md) | **XXXVI. Every dance, even with a lighter star** | [web page](https://dubrzr.github.io/three-body-proofs/results/36-every-dance-with-different-masses/)

# XXXVI. Every dance, even with a lighter star

**Result [X](../10-every-family) says that three equal stars can dance every dance. Is this a privilege of equal stars? No. It is still true when the third star is half as heavy as the two others, and it is still true for three stars of three different masses, when these masses are close enough to 1, 1 and 1/2.**

Result [XLIII](../43-every-dance-for-all-masses) gives the same answer for all masses, by another road. Coq has checked the whole proof here, and only the algebra there.

## Statement

Three bodies in the plane, with masses m₁, m₂, m₃ (G = 1), zero angular momentum. The word of a motion is the list of the bodies which pass in the middle, each time the three bodies are on a line (a *syzygy*).

There is a number ε > 0 with the following property. Take any masses such that |m₁ − 1| < ε, |m₂ − 1| < ε and |m₃ − 1/2| < ε.

1. For every word u of even length in the letters 1, 2, 3, there is a motion without collision, periodic up to a rotation, whose syzygies over one period write a word that becomes u when equal neighbours are erased. There are infinitely many of them: the number of syzygies per period can be as large as one wants.
2. Every infinite sequence of letters is followed by a motion without collision, with the same detour of 34 letters before and after each piece, which cancels.

In particular:

- this holds when the masses are exactly 1, 1 and 1/2;
- this holds for some triples of three different masses.

Only the ratios of the masses matter, since the unit of mass is free: 1, 1, 1/2 or 2, 2, 1 is the same problem.

## What was known

- For equal masses, this is result X of this repository.
- For equal or nearly equal masses and a small angular momentum which is *not* zero, Moeckel and Montgomery ([2015](https://arxiv.org/abs/1412.2263)) realized every class.
- For masses which are clearly different, we have found nothing at zero angular momentum.

## The idea of the proof

The plan is that of result X, but nothing could be kept from its computations, because every trajectory changes with the masses.

1. **A merry-go-round.** We start from one closed dance of these three stars, the dance 12123. It is unstable: the smallest push takes the stars away from it.
2. **Two excursions.** The stars can leave the merry-go-round and come back to it by two ways. The first one, E, comes back in the mirror. The second one, F, goes to a point where the three stars almost stop, then comes back. Together with half a lap of the merry-go-round, H, this makes three pieces, cut into 72 flights from one syzygy to the next.
3. **Every order is possible.** Around each flight there is a small box of starting points, stretched and crossed by the next one. So the pieces can be put end to end in any order allowed by the symmetries, and exactly one motion follows a given order. Coq integrates Newton's equations along the 72 flights with rigorous error bounds.
4. **Three recipes.** Each letter 1, 2, 3 is a recipe made of H, E and F. For instance, the letter 1 is a sequence of these pieces whose word reads f 1 f⁻¹, where f is a fixed detour. When letters are put side by side, the detours cancel.
5. **Where is the light star?** With equal masses, the three stars play the same part, and any exchange of names is a symmetry. Here only the two heavy stars can be exchanged, and even this changes the problem as soon as their masses differ slightly. So the whole proof is carried out for unknown masses, given with an error bar, and it keeps track of the place of the light star at each syzygy. This is why it holds for all the masses close to 1, 1, 1/2, and not only for these three numbers.

## Status

| | |
|---|---|
| Checked by Coq | yes: three theorems in [`coq/DifferentMasses.v`](coq/DifferentMasses.v), from Newton's equations. Thirty-six [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [X](../10-every-family): the definitions, the words and the calculator. The rest of the proof of X is written again for any masses ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Second check | another [program](numerics/check.py), without Coq, finds complete periodic motions for the word of your choice and for the masses of your choice near 1, 1, 1/2. A [second one](numerics/replay.py) replays them with Newton's law only. Done for the words 12 and 22, each time with the masses 1, 1, 0.5 and with the masses 1.001, 1, 0.5 |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/DifferentMasses.v`](coq/DifferentMasses.v): the statements, with every definition. The one file to read if you trust Coq.
- `coq/ConstM.v`, `coq/PoidsM.v`: the masses, given with an error bar. `coq/DonM.v`: the boxes. `coq/WH*.v`, `coq/WE*.v`, `coq/WF*.v`: the 72 flights. `coq/AtlasM.v`: the flights put end to end. `coq/FamillesM.v`: the three recipes.
- The other files ending in `M.v` are those of result [X](../10-every-family), rewritten for any masses. The files which have nothing to do with the masses are taken from its folder.
- [`numerics/`](numerics): the check without Coq.

```
bash coq/verify.sh -j 4                                    # about half an hour with four cores
python3 numerics/check.py 22 --save orbit.csv              # one minute, needs numpy and scipy
python3 numerics/replay.py orbit.csv
python3 numerics/check.py 22 --masses 1.001 1 0.5          # three different masses
```

## Limits

- The number ε of the proof is explicit but tiny: 2⁻⁹², that is about 2 × 10⁻²⁸. The simulation goes much further: it still works with a mass changed by one thousandth. So the real neighbourhood is far larger than the proved one, but it has not been measured.
- Other ratios of masses are open. The merry-go-round 12123 changes with the masses, and new pieces have to be found for each region.
- These motions are very long and very unstable, as in result X. The types are seen up to a rotation of the whole.
