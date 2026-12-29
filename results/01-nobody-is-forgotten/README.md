[All the results](../../README.md) | **I. Each one passes in the middle** | [web page](https://dubrzr.github.io/three-body-proofs/results/01-nobody-is-forgotten/)

# I. Each one passes in the middle

**Three equal masses that stay together: each of them must pass between the two others, again and again.**

**Read the paper: [Three equal masses with zero angular momentum: no letter can be omitted](paper/paper.pdf)** (3 pages).

## Statement

Three equal point masses move in the plane under Newton's law, without collision, with zero angular momentum and fixed centre of mass. A *syzygy of type k* is an instant when the three bodies are on a line with body k strictly in the middle.

- If the motion is bounded for all t ≥ t0, each of the three bodies is in the middle infinitely often.
- If the motion is defined for all time and has negative energy, each body is in the middle at least once.

So no periodic solution, even up to rotation, has a syzygy sequence that omits one of the three symbols, such as 2323…

The proof gives an explicit function of positions and velocities, cubic in the velocities, that strictly decreases as long as body 3 is not in the middle. The key inequality reduces to the positivity of a 6 × 6 matrix of integer polynomials.

## The short proof

For periodic motions there is a much shorter proof, with a function that is linear in the velocities: [three pages](paper/paper.pdf). Its only computation is the expansion of four integer polynomials. The script does it in less than a second, in plain Python, without any library:

```
python3 paper/check.py
```

## What was known

Montgomery proved it in 2005 for the 1/r² potential. For Newton's potential there was only numerical evidence. For small nonzero angular momentum the answer is the opposite: every sequence occurs, up to repeated letters (Moeckel and Montgomery, 2015).

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations |
| Rests on | no other result of this repository ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Second proof | the periodic case, by hand, with another function: [paper](paper/paper.pdf) and [exact check](paper/check.py) |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

[`paper/`](paper): the short proof and its script.

[`coq/`](coq): 26 files. The statements are in `Suites2.v` (`chacun_son_tour`, `chacun_a_l_infini`, `periodique_chacun`, `periodique_2323`), the definitions in `Mouvement2.v`, `Perm2.v` and `Final2.v`. Names and comments are in French.

```
cd coq && sh verifier.sh     # Coq 8.18 and Coquelicot, about 20 minutes, 3 GB of memory
```

## Limits

The masses must be equal. Result [IV](../04-a-light-body-can-be-forgotten) shows that the law fails when one body weighs half as much as the others. Where exactly it stops being true is not known.
