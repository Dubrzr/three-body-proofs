[All the results](../../README.md) | **V. Nine dances that are certain at last** | [web page](https://dubrzr.github.io/three-body-proofs/results/05-nine-more-families/)

# V. Nine dances that are certain at last

**Nine short dances whose existence is now certain.**

## Statement

For three equal masses with zero angular momentum, each of the nine reduced classes

1212, 1213, 121212, 121213, 12121212, 12121213, 12121313, 12121323, 12132123

contains a collision-free solution that is periodic up to rotation. The word is what remains of the syzygy sequence over one period once equal neighbours are erased.

Result [X](../10-every-family) gives a dance to every class, but with thousands of syzygies. These nine are short.

## What was known

For 1213, Montgomery had tried, and Guowei Yu (2017) had treated the potentials 1/r^α with 1 < α < 2. We found no proof for the eight others. Some may have been seen numerically: the thesis of Danya Rose describes more than 300 simulated orbits, and we could not open it.

## Status

| | |
|---|---|
| Checked by Coq | no |
| Rests on | [III](../03-a-refuted-conjecture), [VIII](../08-2375-catalogue-orbits): their two interval programs ([the whole picture](../../README.md#how-the-proofs-rest-on-one-another)) |
| Checked by | validated numerics: every rounding error is bounded |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- Six of them (1212, 1213, 121212, 121213, 12121313, 12132123): [`../03-a-refuted-conjecture/interval`](../03-a-refuted-conjecture/interval), with the CAPD library (`sh compiler.sh`).
- The three others: with the program of result [VIII](../08-2375-catalogue-orbits/interval).

## Limits

Nine examples are not a rule. Up to renaming, direction and starting point, there are fifteen reduced classes with at most eight letters; two of them, 12123123 and 12123213, have no known short orbit.
