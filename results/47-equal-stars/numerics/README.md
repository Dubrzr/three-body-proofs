# Result XLVII: the programs

`bash run.sh` compiles and runs everything (about one minute). The paper is [`../paper/carousel.pdf`](../paper/carousel.pdf).

**Proofs, with interval arithmetic in C++**

- `iv.h`, `tm.h`: intervals, and Taylor expansions of order two in three variables with an interval remainder.
- `one_length.cpp`: the inequality of Lemma 2 and the four bounds on G₉ and G₈ of Lemma 3.
- `triangles.cpp`: the inequality T ≥ τ for all the triangles, from a certificate. `./triangles nine.txt 6.54 9` is Proposition 2; `./triangles close.txt 5.9 13` and `./triangles eight.txt 5.9 13` are the two steps of Proposition 3. The second number is the largest distance, the third one the depth of the subdivision.
- `small.cpp`: the 34 relative equilibria of 3 to 7 equal masses. It finds them by Newton's method, proves with Krawczyk's method that a true solution is next to each of them, checks that they are all different, and encloses p₁ and p₂.

**Certificates**

`nine.txt`, `eight.txt`, `close.txt`. First line: n, degree of the polynomials, number of squares, 1 if p₂ is used and 0 if not, smallest distance, limit for a special pair (0 if there is none), c, λ, τ, σ. Then one line for each square: m, t, g₀, a₀, …, a₃. Last line: the coefficients of the function v (only for n = 8). With u = 1/r and z = 2u − 6/5, each function of the distance is u (a₀ + a₁z + a₂z² + a₃z³).

**Tests, not used in the proof**

- `tests.py`: the formulas of p₁ and p₂ against the eigenvalues, the identity behind the inequality (5) on random points for the three certificates, and the inequality used for Theorem 2.
- `list.cpp`, `list.txt`, `figure.py`: the relative equilibria of 3 to 10 equal masses found numerically, with U, p₁, p₂, and the figure of the paper. For n ≥ 8 nothing proves that the list is complete, and the proof does not use it.

**The search for 4 to 7 stars**

`search.cpp` is a fast copy of the search which Coq does (files `Lp`, `Heur`, `Low` and `Prog` of [`../coq`](../coq)), with the same number of steps. It is used only to cut the work into parts of about the same size. `g++ -O3 -ffp-contract=off -o search search.cpp`, then `./search 5 count -` counts the steps for five stars.

`results.txt` is the output of `bash run.sh`.
