[All the results](../../README.md) | **IV. A light body can be forgotten** | [web page](https://dubrzr.github.io/three-body-proofs/results/04-a-light-body-can-be-forgotten/)

# IV. A light body can be forgotten

**If one of the three bodies weighs half as much as the others, it can avoid the middle for ever.**

## Statement

For masses 1, 1, 1/2 and zero angular momentum, there is a collision-free solution, periodic up to rotation, whose syzygy sequence is 1 2 1 2 …, with nothing erased. The light body is never in the middle.

So the law of result [I](../01-nobody-is-forgotten) does not extend to all masses.

## What was known

Connor Jackman proved it in 2018 for a very light and very distant third body. What seems new is a proof for a nearby body, half as heavy as the others.

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations |
| Rests on | [III](../03-a-refuted-conjecture): the definitions, and the program which follows a motion with error bars ([the whole picture](../../README.md#how-the-proofs-rest-on-one-another)) |
| Second check | two independent interval programs (Arb, CAPD) |
| Reviewed by a specialist | no |
| New | partly known |

## Files

The files are those of result III: [`../03-a-refuted-conjecture/coq`](../03-a-refuted-conjecture/coq), statement in `BalletD.v` (`ballet_D`, `suite_1212`, `jamais_3`), and [`../03-a-refuted-conjecture/interval`](../03-a-refuted-conjecture/interval), case B.

## Limits

One orbit, one set of masses. In simulations it persists up to a mass of 0.615 for the light body. Between 0.615 and 1, we do not know.
