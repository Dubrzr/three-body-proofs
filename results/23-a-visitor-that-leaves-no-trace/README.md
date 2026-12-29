[All the results](../../README.md) | **XXIII. A visitor that leaves no trace** | [web page](https://dubrzr.github.io/three-body-proofs/results/23-a-visitor-that-leaves-no-trace/)

# XXIII. A visitor that leaves no trace

**Two twin stars turn around each other on a perfect circle. A third star arrives from very far away and dives through the middle of the circle, which upsets everything. Can it go away and leave the twins on exactly the same perfect circle, as if nothing had happened? Yes, if its mass is well chosen and if it passes twice. If it passes only once, never.**

## Statement

The twins have the same mass M. The visitor, of mass μ, stays on the vertical line through the centre of the twins, which remain symmetric to each other with respect to this line: this is the *isosceles* three-body problem in space. All three masses attract, and the twins do feel the visitor.

1. **Two passages are enough.** Choose any mass M, any radius a, and any energy −h which leaves some speed to the visitor when it is far away: since the circular pair alone has the energy −M²/4a, this means 0 < h < M²/4a. Then there are infinitely many masses μ, all smaller than 2M, for which the following motion exists. The visitor comes from infinitely far below, passes through the pair, stops above it, falls back through the pair and leaves for ever, below. The twins come from the circle of radius a in the infinite past, and they join the circle of radius a again in the infinite future. There is never a collision, and what follows the stop is what came before it, played backwards.
2. **One passage is never enough.** Whatever the masses, the radii and the energy, a visitor which comes from below, passes through the pair once and leaves above cannot find the twins on a circle and leave them on a circle.
3. **The reason.** When the twins come from a circle, they are always getting closer to each other at the instant of the first passage, whatever the masses and the energy.

## The question

In [*Halfway between Heaven and Hell*](https://arxiv.org/abs/2603.18434) (March 2026), Richard Montgomery looks for motions with a negative energy which never come close to a collision. His Question 5 can be put this way: in the isosceles problem in space, with three masses which are not zero, are there collision-free motions of energy −h for which the pair tends to a circle of radius a both in the distant past and in the distant future, for any a with 2m/a > h? He adds an option: can the potential U also stay above 2m/a all the time?

The answer to the first part is **yes**: for every radius and for every energy which leaves some speed to the visitor at infinity, provided that the mass of the visitor is well chosen. The option is the subject of result [XXXIII](../33-the-grip-must-loosen): U always goes below its value for the circular pair alone, but as little as one likes.

## What was known

- If the visitor has no mass at all, the twins do not feel it, and one passage is enough. This is the problem of Sitnikov (1960), famous for its chaos when the orbits of the twins are slightly elongated. Alekseev (1969) extended it to visitors which have a mass. The introduction of [this article](https://arxiv.org/abs/2207.14351) by Guardia, Martín, Paradela and Seara tells the story.
- When the visitor has a mass, Chesley ([1999](https://doi.org/10.1017/S025292110007264X)) explored the problem on a computer and described where the motions which escape are. The motions of this page are not discussed there.
- In the plane, Moeckel ([2026](https://arxiv.org/abs/2603.08833)) proved that there are motions with a negative energy whose potential always stays above any number given in advance.
- What is new, as far as we know: the three statements above, and their check by a proof assistant.

## How it works

1. **A distance which cannot grow too fast.** While the visitor is coming, the state of the twins turns around a point which moves slowly. One cannot get away from such a point faster than the point itself moves. So twins which come from a circle stay almost on a circle, within explicit bounds, until the visitor is there.
2. **One passage is never enough.** The same remark, used a second time, shows that the twins are getting closer at the instant of the first passage. Suppose now that there is only one passage and that the twins end on a circle. Play the film backwards and upside down: it shows the same situation, so the twins are getting closer in this film too, that is, moving apart in the real one. This is a contradiction.
3. **A critical mass.** A very light visitor always leaves above. A visitor of mass 2M is always stopped, then falls back: this is the only computation of the proof, with bounded rounding errors. Between the two there is a critical mass, for which the visitor slows down for ever without ever stopping.
4. **All the time in the world.** Just above the critical mass, the visitor stops after a time which can be as long as one likes, and the twins turn as many times as one likes before the stop. On their orbits, which are no longer circles, they are sometimes getting closer and sometimes moving apart. So there are infinitely many masses for which, at the instant of the stop, they do neither.
5. **The film played backwards.** For these masses, at the same instant, the visitor neither rises nor falls and the twins neither get closer nor move apart. From there, the future can only be the past played backwards. The twins came from a circle: they go back to it.

<details><summary>For specialists</summary>

Let r be the distance of the twins to the axis, z the height of the visitor above their plane, and take units in which the circle of the given angular momentum has radius 1. With the angle of the pair as a clock, v = 1/r − 1 satisfies v″ + v = F, where F = 4(μ/M)(1 + x²)<sup>−3/2</sup> and x = z/r. This is Binet's equation, exact here.

*Approach.* As long as F increases, (v − F)² + v′² ≤ F²: the point (v, v′) turns around (F, 0), and its distance to this moving centre cannot grow faster than F. If the pair comes from a circle, this gives 0 ≤ v ≤ 2F and |v′| ≤ F until the first passage. The assumption that F increases is itself a consequence, since dx/dθ = L = r z′ − z r′ increases when v ≥ 0.

*First passage.* The same remark applied to v′ and F′ gives v′ ≥ 0 as long as F is convex, that is for x ≤ −1/2. In addition L² ≥ 16(1 + x²)<sup>−1/2</sup> for x ≤ −√3, so L ≥ 2.67 from x = −2 on. The end of the approach is then so quick that v stays below F between x = −1/2 and x = 0, hence v′ > 0 at the passage. No assumption on the masses, on the energy or on the speed at infinity.

*Two passages.* For a fixed energy, the motion whose pair comes from the circle is unique up to time and rotation; it is built as a limit of circular starts at height −n, uniformly in μ, with an inequality between two approaches. Capture for μ = 2M is certified for all the energies by polynomial models in three parameters (236 steps, four ranges of energy). At the infimum μ₀ of the captured masses the visitor escapes with zero limit speed. For μ slightly above μ₀, the time of the stop tends to infinity, the pair turns almost rigidly while the visitor is far away, and the radial speed of the pair at the stop changes sign infinitely many times. Reversibility does the rest: the motion is homoclinic to the circular pair at infinity.

With the symmetry, only one number has to vanish at the stop, and the mass of the visitor is the parameter which achieves it. Without the symmetry there would be two.

</details>

## Status

| | |
|---|---|
| Checked by Coq | yes, in full, from Newton's equations: the three statements and all the definitions are in [`coq/Visitor.v`](coq/Visitor.v). Twenty-three [altered versions](coq/TAMPERING.md) were rejected, as they should be |
| Rests on | [XX](../20-any-past-any-future): general lemmas, and polynomials which carry an error bar ([the whole picture](../../CHECKS.md#how-the-proofs-rest-on-one-another)) |
| Reviewed by a specialist | no |
| New | as far as we know |

## Files

- [`coq/Visitor.v`](coq/Visitor.v): the definitions and the three statements. [`coq/NoTrace.v`](coq/NoTrace.v): the theorem `two_passages_are_enough`. [`coq/Once.v`](coq/Once.v): the theorems `one_passage_is_never_enough` and `first_passage`.
- `coq/Premier.v`: the approach, for any masses (points 1 and 2 above). `coq/Seuil.v` and `coq/Retour.v`: the critical mass and the infinitely many good masses (points 3 and 4). `coq/Symetrie.v`: the film played backwards. `coq/Pol3.v`, `coq/Pas3.v` and `coq/Cert3.v`: the certified computation.
- [`numerics/visitor.py`](numerics/visitor.py): finds the first good masses for three energies, then checks one motion for each energy with ordinary numbers, towards the future and towards the past.

```
bash coq/verify.sh             # about five minutes; it also compiles twelve general tools of result XX
python3 numerics/visitor.py    # about a minute, needs numpy and scipy
```

With M = 1, a = 1 and h = 1/8, the program finds a critical mass near 0.40, and the masses 0.518461, 0.483078, 0.467147, ... For the first one, the visitor stops at the height 14.87 while the twins, for a moment, are 7.4 times farther apart than on their circle.

## Limits

- The mass of the visitor has to be adjusted. When the three masses are given in advance, the theorem does not say for which radii such a motion exists, and it should not be expected for every radius: a coincidence is needed.
- In all these motions, the potential U goes below its value for the circular pair alone at some instant: this is a theorem, see result [XXXIII](../33-the-grip-must-loosen).
- The paper does not define the units of the condition 2m/a > h. The condition used here, h < M²/4a, is the exact one for the visitor to keep some speed at infinity. The case of equality is not covered by statement 1, but it is covered by statements 2 and 3.
- These motions are unstable: the smallest change of the mass or of the start leaves the twins on slightly elongated orbits.
