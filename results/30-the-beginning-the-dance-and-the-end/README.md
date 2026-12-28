[All the results](../../README.md) | **XXX. The beginning, the dance and the end** | [web page](https://dubrzr.github.io/three-body-proofs/results/30-the-beginning-the-dance-and-the-end/)

# XXX. The beginning, the dance and the end

**A star comes from very far and meets two others. The three of them dance. Then one of them leaves for ever. For three equal stars, you choose everything in advance: the star that comes, the dance, and the star that leaves. You can also decide that nobody ever leaves.**

![Sixteen pictures in a table. In each row the same star comes, or nobody does. In each column the same star leaves, or nobody does. In between, the three coloured paths are tangled in a different way each time.](numerics/table.png)

*Sixteen motions of three equal stars, computed with Newton's equations. The row says which star comes, the column says which star leaves. The faint lines are the past, the bright ones the future. "Nobody" means that the three stars have always been dancing together, or that they will always dance together.*

## Statement

Three stars of the same mass move in a plane, under Newton's attraction. Their total energy is negative, so they can never all fly apart. The trio does not spin as a whole (its angular momentum is zero).

From time to time, the three stars are on a line. We write down the number of the star that is in the middle. The list of these numbers is the *dance*. As in result [X](../10-every-family), two equal neighbours erase each other: a star that passes between the two others and comes back at once has undone its step.

**Theorem 1.** Choose a star j, any finite list u of the numbers 1, 2, 3 (as long as you like, or empty), and a star k, the same as j or another one. There is a motion without collision, for all the times, past and future, such that:
- in the past, the star j comes from infinity, towards the two others which are close together;
- then the three stars dance, and their list becomes u when equal neighbours are erased;
- then the star k leaves for ever, and the two others stay together.

**Theorem 2.** Choose a star j and an endless list. There is a motion without collision in which j comes from infinity, and then nobody ever leaves: the three stars stay close to one another and follow the list for ever.

**Theorem 3.** The same, backwards in time. The three stars have been dancing for ever, along an endless list that you choose. Then the star that you choose leaves for ever.

Together with result [X](../10-every-family), which gives the dances without beginning and without end, this fills the whole table:

| | 1 leaves | 2 leaves | 3 leaves | nobody leaves |
|---|---|---|---|---|
| **1 comes** | any dance | any dance | any dance | any endless dance |
| **2 comes** | any dance | any dance | any dance | any endless dance |
| **3 comes** | any dance | any dance | any dance | any endless dance |
| **nobody comes** | any endless dance | any endless dance | any endless dance | any endless dance |

So, for these three stars, the past does not decide the future, not even a little: every beginning goes with every dance, and with every end.

"Comes from infinity" and "leaves for ever" have a precise meaning here. The two other stars stay at distance less than 1 from each other, while the distance from the lonely star to both of them is at least 6 + 1.1 × (the time), and the lonely star is never between them.

## What was known

- [Chazy](https://doi.org/10.24033/asens.739) made the list of the possible pasts and futures in 1922. Whether every past goes with every future was a long story: it is told in result [XX](../20-any-past-any-future).
- In 2007, [Moeckel](https://doi.org/10.1134/S1560354707050012) treated the plane, for a large set of masses, when the trio spins a little. In his motions, the star which comes and the star which leaves can already be chosen, and the dance in between, which passes very close to triple collisions, can be as long as one likes.
- In 2014, [Moeckel and Montgomery](https://arxiv.org/abs/1412.2263) used the same method to obtain every list, for periodic motions of three equal or nearly equal masses, again when the trio spins a little. The case without any spin was left open. It is result [X](../10-every-family) of this repository.
- For all masses except three equal ones, [Guardia, Martín, Paradela and Seara](https://arxiv.org/abs/2207.14351) proved in 2022 that all the kinds of past go with all the kinds of future in the plane.
- Result [XIII](../13-the-ending) chooses the dance and the star which leaves, but its three stars start from rest: nobody comes from infinity.
- What is new here, as far as we know: for three equal masses and no spin at all, the star which comes, the whole list, and the star which leaves are chosen together. And the proof is checked by a proof assistant.

## How it works

1. **A way out.** Result [XIII](../13-the-ending) built a path of 143 small flights which starts from a periodic motion, the *merry-go-round* of result X, and ends with a star thrown so far and so fast that it can never come back.
2. **A way in is a way out, seen backwards.** Newton's equations are the same when time runs backwards. So we read the same path from its end to its beginning. A star comes from infinity, and joins the merry-go-round.
3. **In between, the dance.** Around the merry-go-round there are loops which write any list (result X). The way in and the way out write letters of their own, always the same ones. So we choose loops which first erase the letters of the way in, then write u, then erase in advance the letters of the way out.
4. **Who is who.** The way in always brings the star which holds a given place, and the way out always throws the star which holds a given place. But the loops exchange the places. Giving the names at the beginning decides who comes. Then there is exactly the freedom that we need to decide who leaves.
5. **No way out.** If we never take the way out, we get Theorem 2: an endless list of loops. Each flight lasts at least a fixed time, so the motion exists for ever, and it stays bounded. Theorem 3 is Theorem 2 seen backwards.
6. **From boxes to a true motion.** Each flight joins a small box of positions and velocities to the next one. Coq has followed all these flights with a bound on every rounding error, for the results IX to XIII. In a chain of such boxes there is always a true solution of Newton's equations. Here, whatever happens inside the first box, a star comes from infinity. And whatever happens inside the last one, a star leaves for ever.

<details><summary>For specialists</summary>

- Three unit masses, G = 1, energy −1, zero angular momentum. For every pair of bodies (j, k) and every finite word u, there is a collision-free solution on the whole line which is hyperbolic-elliptic at −∞ with the body j escaping, hyperbolic-elliptic at +∞ with the body k escaping, and whose syzygy word between the two asymptotic regimes reduces to u.
- For every j and every infinite word u, there is a solution which is hyperbolic-elliptic at −∞ with the body j escaping, and bounded at +∞, whose reduced word is u: the first n letters of the reduced word stabilize. More precisely, after k(n) syzygies the word reduces to u₀…u₍ₙ₋₁₎ followed by a fixed tail of 135 letters which depends only on j. The bound comes from a common bound on the boxes and on the durations of the flights.
- The letters of the escape path of result XIII give a finite word w. In the free product of three groups of order two, the arrival contributes a conjugate of w⁻¹ and the departure contributes w, after the permutation of the names carried by the loops in between. So the word which must be written by the loops is w' u w'' for two explicit words. The parity of its length is constrained by the permutation which is needed, and is adjusted with a loop which writes nothing and exchanges two bodies. All this is decided by the kernel of Coq.
- The boxes are joined by the certified links of results X, XI and XIII: along a link, the expanded coordinates are determined by the future and the contracted ones by the past, by a map which contracts distances by 63/64. For a finite chain, the coordinates which nothing determines at the two ends are set to zero. The whole chain is then a contraction of the space of bounded sequences, and its fixed point is the solution.

</details>

## Status

| | |
|---|---|
| Checked by Coq | yes: the three statements and their definitions are in [`coq/BeginningDanceEnd.v`](coq/BeginningDanceEnd.v). They use only the usual axioms of the real numbers in Coq, and its 63-bit integers. 24 altered versions were [rejected](coq/TAMPERING.md) |
| Rests on | [XIII](../13-the-ending): the loops which write any dance, and the way out of XIII. Read backwards in time, the way out becomes a way in ([the whole picture](../../README.md#how-the-proofs-rest-on-one-another)) |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/BeginningDanceEnd.v`](coq/BeginningDanceEnd.v): the statements `every_arrival_every_dance_every_departure`, `every_arrival_then_every_endless_dance` and `every_endless_dance_then_every_departure`, with the three theorems.
- `Deux32.v` and `Chaine32.v`: a finite chain of flights with infinity at both ends. `Mouv32.v`: the same for three stars in the plane, with their names. `Mots32.v`: the words. `Trajet32.v`: Theorem 1. `Sansfin32.v` and `Capture32.v`: Theorem 2. `Final32.v`: the certified flights of results IX to XIII are put in.
- [`coq/verify.sh`](coq/verify.sh) compiles these nine files in about one minute, and prints the axioms. It needs the compiled files of results X, XI, XII and XIII, which take a few hours. [`coq/TAMPERING.md`](coq/TAMPERING.md): the altered versions.
- [`numerics/motions.py`](numerics/motions.py): it solves Newton's equations for the motions of `numerics/motions.json`, and says which star comes, which steps are danced, and which star leaves. [`numerics/picture.py`](numerics/picture.py): the picture above.

```
for r in 10-every-family 11-every-braid 12-from-rest-to-rest 13-the-ending; do bash ../$r/coq/verify.sh -j 4; done     # a few hours
bash coq/verify.sh                    # about one minute
python3 numerics/motions.py           # about fifteen seconds, needs numpy and scipy
```

## Limits

- Three equal masses, in a plane, without spin.
- The motions of the theorem are not those of the picture. The picture shows short dances, found by trying many starts on a computer: it is an ordinary computation, not a proof. The motions of the theorem are built from the merry-go-round, and they have hundreds of alignments, most of which erase one another.
- They are extremely unstable. Nobody could aim so well with real stars.
- The theorem says that every story exists. It does not say how often each of them happens.
