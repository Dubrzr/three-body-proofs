[All the results](../../README.md) | **III. A dance that was thought impossible** | [web page](https://dubrzr.github.io/three-body-proofs/results/03-a-refuted-conjecture/)

# III. A dance that was thought impossible

**A specialist thought that a certain dance was impossible. Here it is.**

## Statement

For three equal masses with zero angular momentum, there is a collision-free solution, periodic up to rotation, whose syzygies over one period are exactly

1 2 3 3 2 3 3 2.

When two equal neighbours are erased (they can be undone by a deformation without collision), 1 2 remains. This is a *tight binary* class.

## What was known

Montgomery conjectured that no such solution exists (Conjecture 1 of *Blow-up, homotopy and existence for periodic solutions of the planar three-body problem*). Computer searches could hardly find it: the 695 orbits of Li and Liao start from a symmetric position that excludes this class, and Danya Rose (2015) stopped near triple collisions. This orbit comes close to one: its smallest size is a hundred times smaller than its largest.

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations |
| Rests on | [I](../01-nobody-is-forgotten): the definitions: a motion of three bodies, its alignments, its sequence ([the whole picture](../../README.md#how-the-proofs-rest-on-one-another)) |
| Second check | two independent interval programs (Arb, CAPD) |
| Reviewed by a specialist | no |
| New | no: someone else had found a similar counterexample about a month earlier. We learned it after publishing. The reference will be added here as soon as we have it. The proof in Coq is independent |

## Files

- [`coq/`](coq): 83 files, shared with result [IV](../04-a-light-body-can-be-forgotten). The statement is in `BalletS.v`: `ballet_S`, `conjecture_1` and its negation `conjecture_1_fausse`.
- [`one_minute_check.py`](one_minute_check.py): the starting positions and velocities, and an ordinary integration that reads the sequence. It takes one second. It is a check, not a proof.
- [`interval/`](interval): the two interval programs, also used for results IV and [V](../05-nine-more-families).

```
cd ../01-nobody-is-forgotten/coq && sh verifier.sh     # the definitions come from result I, 20 minutes
cd ../../03-a-refuted-conjecture/coq && sh verifier.sh  # 25 minutes on two cores
```

## Limits

One orbit refutes a conjecture but does not say what is true instead. Result [X](../10-every-family) does.
