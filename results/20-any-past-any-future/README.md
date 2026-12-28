[All the results](../../README.md) | **XX. Any past, any future** | [web page](https://dubrzr.github.io/three-body-proofs/results/20-any-past-any-future/)

# XX. Any past, any future

**When three stars do not have enough energy to fly apart, only four things can happen in the end. The same four are possible in the past. For three equal stars, all the sixteen histories exist.**

## Statement

Three bodies of mass 1 move in space (G = 1). When their energy is negative, they can never all fly apart, and Chazy showed in 1922 that only four things can happen in the end:

| | What happens |
|---|---|
| **Bounded** | the three bodies stay at a bounded distance for ever |
| **Parabolic** | one body leaves for ever, and its speed tends to zero; the two others stay together |
| **Hyperbolic** | one body leaves for ever, and keeps some speed; the two others stay together |
| **Oscillating** | one body goes farther and farther, without any limit, but comes back near the two others again and again |

The same four behaviours are possible in the past, when time runs backwards.

> **For each choice of a past and of a future among these four, there is a motion of the three bodies, defined for all times and without any collision, which has this past and this future.**

All these motions have the same energy, −1/16, and the same angular momentum, 1. The triangle is always isosceles: the bodies 1 and 2 turn around a vertical axis, opposite to each other, and the body 3 goes up and down on this axis.

So a trio which has always been quiet can lose a star one day. A star which comes from infinity can be captured for ever, or start to oscillate, or leave again. Knowing the kind of the past says nothing about the kind of the future.

## What was known

- [Chazy](https://doi.org/10.24033/asens.739) made the list of the final motions in 1922. Nobody knew whether oscillating motions exist, and he wondered whether the past and the future must be of the same kind.
- Sitnikov (1960) and then Alekseev (1968-1969) answered both questions when the third body is very light, or light enough. Moser's book of 1973 made this example famous.
- [Moeckel](https://doi.org/10.1137/0515065) studied the same isosceles problem as here in 1984, for a small angular momentum and under conditions on the masses, and found motions which are captured and motions which oscillate. We could not read the full article, so we cannot say whether three equal masses satisfy his conditions. In 2007 he treated the plane, for almost all masses, again for a small angular momentum.
- [Guardia, Martín, Paradela and Seara](https://arxiv.org/abs/2207.14351) proved in 2022 that all the combinations exist in the plane, for all masses except three equal ones.
- Result [VII](../07-ever-farther-and-back) of this repository gives the sixteen combinations for three equal masses in the plane, without rotation. It rests on validated numerics, not on Coq.
- What is new here, as far as we know: the sixteen combinations for three equal masses in space, with an explicit energy and an explicit angular momentum, and a complete check by a proof assistant.

## How it works

1. **One passage, computed.** The body 3 arrives from the height −142 and crosses the pair once. At that moment, the way in which the pair opens or closes can be chosen inside a tiny window, two ten-thousandths wide on each side. At one end of the window, the body 3 comes back. At the other end, it leaves for ever. Coq follows the whole window at once, in 138 steps, with a bound on every rounding error. This is the only long computation, and it takes five minutes.
2. **A long absence, without computation.** If the body 3 is gone for a very long time, it comes back with almost exactly the energy that it needs to escape. Meanwhile the pair has turned many times, and the shape of its orbit has hardly moved. So the return depends only on one thing: where the pair is on its orbit when the body 3 arrives.
3. **A path gives a path.** Take a line of starts which crosses the window from one end to the other. Between the ends, the absence takes all the lengths, up to infinity. So the pair is found at every place of its orbit, again and again. Hence, among these starts, there is a smaller line for which the returns cross the window from one end to the other. The game starts again.
4. **Any list of absences.** So one can choose in advance the length of each absence, one after the other, as long as they are all long enough. Always the same length: the motion is bounded. Longer and longer: it oscillates. One of them becomes infinite: it is parabolic. Stop at the end of the window: it is hyperbolic.
5. **The past.** Seen backwards in time, the motion obeys the same laws, so the absences of the past can be chosen as well. The two halves are joined by a limit.

<details><summary>For specialists</summary>

Let r be half of the distance between the bodies 1 and 2, z the height of the body 3 above their plane, ρ² = r² + z², and s = t/2. Then r″ = 1/r³ − 1/r² − 4r/ρ³ and z″ = −12z/ρ³, with the energy r′²/2 + 1/(2r²) − 1/r + z′²/6 − 4/ρ = −1/8. The pair seen from infinity has a semi-axis 4 (for r) and the eccentricity √3/2. We use the eccentric anomaly E as a clock, ds = 2r dE, and the energy keeps r between 1/10 and 40, so all the solutions are global and there is no collision.

- **Window.** At z = −142, z′ > 0: |r′ − p₀| ≤ P and |r − r₀| ≤ δ with p₀ = 0.0120375943, P = 0.0002005366, r₀ = 7.4585308936, δ = 0.0017860633. After the clock has advanced by about 47, z is between 95.8 and 96.1. The solution is enclosed by polynomials of total degree 7 in the two parameters, with integer coefficients (110 bits) and a weighted norm for the truncated terms; the Taylor series in time have order 36.
- **Far away.** Let h = z′²/6 − 4/z. It increases on the way out and decreases on the way back, while h + 130/z³ does the opposite as long as r² ≤ 65. So h ≥ 0 after the passage means an escape, h + 130/z³ < 0 means a return in bounded time, and after an absence which climbs above 1.1 million, −4.92·10⁻⁵ ≤ h < 0 at z = 142. The Laplace vector of the pair moves by less than 0.04 in total.
- **Topology.** The first return time, cut at a large bound, is continuous along a path which joins the two edges r′ = p₀ ± P. The intermediate value theorem, applied to the angle of the pair at the return and then to r′, gives a sub-path whose returns join the two edges again. No transversality of invariant manifolds is needed.
- **Limits.** For finite lists of absences in the past and in the future, the points form a nested family of sets in the window. An accumulation point has the two chosen fates, because each condition is closed on bounded intervals of time. A parabolic half is a limit of motions with one longer and longer absence. The past is hyperbolic on the edge r = r₀ − δ, where h > 0.

The proof does not give the size of the first absences explicitly, and it does not say that the set of bounded motions is hyperbolic.

</details>

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations: [`coq/AnyPastAnyFuture.v`](coq/AnyPastAnyFuture.v). Some [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [XIX](../19-the-pythagorean-problem): the same engine, and general lemmas on differential equations ([the whole picture](../../README.md#how-the-proofs-rest-on-one-another)) |
| Second check | an [ordinary computation](numerics/one_passage.py) gives the same passage |
| Reviewed by a specialist | no |
| New | yes for three equal masses, as far as we know, with the reservation above about the article of 1984 |

## Files

- [`coq/Fates.v`](coq/Fates.v): the statement, with every definition (Newton's equations, the four fates, the energy, the angular momentum). It fits on one page.
- [`coq/AnyPastAnyFuture.v`](coq/AnyPastAnyFuture.v): the theorem.
- `coq/CertC.v`, `coq/CertOK.v`: the 138 steps of the passage, and the check. `coq/Mod*.v`, `coq/PasCode2.v`: the arithmetic on polynomials with an error bound, and its proof.
- `coq/Flot.v`, `coq/Phy.v`: the motion exists for all times and depends continuously on the start.
- `coq/Loin.v`, `coq/Absence.v`: the long absences. `coq/Chemin*.v`: a path gives a path. `coq/Suites.v`, `coq/Limite2.v`, `coq/Seize.v`: lists of absences and limits.
- [`numerics/one_passage.py`](numerics/one_passage.py): the ordinary computation, a few seconds, plain Python.

```
bash coq/verify.sh          # about ten minutes
```

## Limits

- The trio is always isosceles, and three bodies in a plane are not covered.
- The absences have to be extremely long: the body 3 climbs above 1.1 million, while the pair is at most 15 wide. Shorter ones certainly exist, but they are not treated.
- One energy and one angular momentum. Changing the scale gives all the pairs with the same product of the energy by the square of the angular momentum.
- Nothing is said about how rare each history is.
