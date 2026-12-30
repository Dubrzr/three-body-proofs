[All the results](../../README.md) | **XLII. Any knot, with enough stars** | [web page](https://dubrzr.github.io/three-body-proofs/results/42-every-braid-of-n-stars/)

# XLII. Any knot, with enough stars

**Take four stars, or ten, or a hundred. Choose any braid. There is a motion of the stars, under gravity alone, which weaves exactly this braid, without ever touching, and which then starts again.**

**Read the paper: [Every braid type is realized in the planar N-body problem](paper/braids.pdf)** (8 pages).

![The stars wait on one orbit and leave it one at a time for a dance; three dances of two stars make a trefoil](paper/idea.png)

## Statement

Let N ≥ 4. Take two suns of mass 1/2 and N − 2 stars of the same small mass m. If m is small enough, every braid type on N strands which exchanges only bodies of equal masses is realized by a solution of the planar Newtonian N-body problem, without collision, with zero angular momentum, and periodic up to a rotation. For all masses close to these ones, every pure braid type is realized too.

So every knot and every link is drawn by the small stars. For the trefoil knot four bodies are enough: two suns and two stars.

The masses are very unequal: how small m must be is not explicit, and in the examples that we computed with four bodies it is 10⁻¹⁵ or less. For equal masses we have no answer.

## The question

It is the third question of the book of Richard Montgomery, *Four Open Questions for the N-Body Problem* (Cambridge University Press, 2025): is every braid realized? In other words, is every braid type on N strands realized by a periodic solution of the planar N-body problem? The question does not fix the masses. For N = 3, Moeckel and Montgomery answered yes in 2015, for masses close to equal and a small angular momentum.

## What was known

- N = 3: [Moeckel and Montgomery](https://arxiv.org/abs/1412.2263) (2015).
- N ≥ 4: particular families of braids only, for instance [Fontaine and García-Azpeitia](https://arxiv.org/abs/1906.07702) (2021), and [Kajihara, Kin and Shibayama](https://arxiv.org/abs/2505.01867) (2025), who recall that the question is open.
- We searched on 30 December 2026, and found no answer for N ≥ 4.

## How it works

1. **Two suns and one crossroads.** The two suns fall on each other and bounce, again and again. A small star can follow, between them, one very unstable orbit K, forever. All the small stars wait there.
2. **Four dances.** We found four ways to leave K. Three of them, p, q3 and q4, make a tour around the suns and come back to K. In the fourth one, r, the star stops for an instant and goes back on its own path. All the stars take it together, and then they can undo what they did before: this gives the inverse of a braid.
3. **The rule of the game.** The waiting stars stand in a row. A star leaves from an end of the row, dances, comes back beside the same end, and takes any place that we choose in the row. The place depends only on the date of its next dance.
4. **Enough for everything.** Each dance is a loop around the two suns and around the row. A computation of five lines in the free group shows that these loops, together with the exchanges of places, generate all braids.
5. **Real masses.** All this is done with stars so light that they do not feel each other. Such motions are very unstable, but they are robust in another sense: when the stars get a small mass, a motion with the same programme still exists.

## Status

| | |
|---|---|
| Checked by Coq | in part. One star in the field of the two suns: yes. [`coq/FiveOrbits.v`](coq/FiveOrbits.v) gives the statement in plain words: five solutions, defined for all times, with their first positions, their symmetries, and the way they come from K. [`coq/Sums.v`](coq/Sums.v): a star which dances never decides alone in which sense the suns turn. [`coq/Words.v`](coq/Words.v): the loops of the dances generate everything. The step from one star to N stars is a proof written by hand, in the paper |
| Rests on | [III](../03-a-refuted-conjecture): numbers which carry an error bar ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Checked again on the published files | on GitHub's machines, 30 December 2026, 23:01 UTC: accepted ([log](https://github.com/Dubrzr/three-body-proofs/actions/runs/52845799554/job/163590668120)) |
| Read by a program | the loops of the dances, from the positions checked by Coq ([`numerics/words.py`](numerics/words.py)) |
| Tests, not used in the proof | true solutions of the four-body and five-body problems, with stars of equal masses, among them a trefoil knot and a braid which is done and then undone ([`numerics/four_bodies.py`](numerics/four_bodies.py)); the rule of the game and the inverses for stars without mass ([`numerics/rows.py`](numerics/rows.py)) |
| What must be trusted | Coq 8.18 and its usual axioms (real numbers, classical logic, functional extensionality, machine integers), and the written proof |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`paper`](paper): the paper and its source.
- [`coq`](coq): the formal proof. `bash verify.sh -j 4` compiles everything, in one to two hours on four processors. The data are cut in 392 links: `D_hub` and `D_fin` for K, `D_tr` for the departures, `D_p1` for p, `D_b2` for q3, `D_b4` for q4, `D_br` and `D_bz` for r. The network and its relations are in `Theoreme.v` and `Theoreme2.v`, the passage from the network to solutions defined for all times in `Colle.v` to `Approche.v`, and the final statement in `FiveOrbits.v`. `Sums.v` compares the angular momenta at the collisions, and `Words.v` does not need the other files. [`TAMPERING.md`](coq/TAMPERING.md) lists altered versions which Coq rejects.
- [`numerics`](numerics): the positions of the dances, the program which reads the loops, and the tests.
