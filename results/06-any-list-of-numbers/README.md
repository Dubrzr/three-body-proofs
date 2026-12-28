[All the results](../../README.md) | **VI. Any list of numbers** | [web page](https://dubrzr.github.io/three-body-proofs/results/06-any-list-of-numbers/)

# VI. Any list of numbers

**Dictate a phone number, or all the digits of pi: there is a motion of three bodies that recites them.**

## Statement

Three equal masses, zero angular momentum. The bodies can follow an unstable merry-go-round for as many turns as one likes, leave it, make a figure, and come back with their places exchanged.

- **Theorem A.** For every integer n ≥ 0 there is a collision-free choreography, periodic in the inertial plane, where the three bodies follow one closed curve. Its syzygy word has 3(122 + 16n) letters, has no repeated neighbours and is not a power of a shorter word. So infinitely many primitive free homotopy classes are realized.
- **Theorem B.** Every bi-infinite sequence of nonnegative integers is realized by a collision-free solution: between two figures, the bodies make the prescribed number of extra turns.

## What was known

Moeckel and Montgomery (2015) realized all classes for small *nonzero* angular momentum and left the zero case open. Proving symbolic dynamics with covering relations is an established method: Wilczak and Zgliczyński did it in 2003 for a comet of negligible mass near Jupiter. What would be new is to do it with three equal masses. Moeckel also mentions older work near triple collision that we could not read.

## Status

| | |
|---|---|
| Checked by Coq | yes, for n ≥ 4 (at least ten turns between two figures) |
| Rests on | [III](../03-a-refuted-conjecture): the definitions, and the program which follows a motion with error bars ([the whole picture](../../README.md#how-the-proofs-rest-on-one-another)) |
| Checked by validated numerics | all n ≥ 0, by two independent programs |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/`](coq): 172 files, statements in `Manege6.v` (`theoreme_A`, `theoreme_B`, `theoreme_mots`).
- [`interval/`](interval): `preuve.md` holds the full proof (in French), `preuve2.cpp` the self-contained program.

```
cd coq && sh verifier.sh          # about an hour and a half
cd interval && sh compile.sh      # one minute, a C++17 compiler
```

## Limits

The sequences realized are those of this construction, not all of them. All reduced classes are obtained in result [X](../10-every-family), at the price of repeated letters.
