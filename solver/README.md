# Exact SNIEP₅ solver

Run these commands in the solver directory with Python 3.9 or later, SymPy 1.14.0 and Node.js available. See the [release reproduction instructions](../README.md#exact-algebra-and-rational-spectrum-regression) for the virtual environment setup.

```sh
python3 sniep5.py 1000 363 350 -680 -747 --out result.json
python3 core_solver.py --coeff 1 -8 -863 4439 152046 -1120815 --out core_result.json
node exterior_exact.js
OMP_NUM_THREADS=1 python3 regression.py
```

For negative fractions, place `--` before the five eigenvalues so that the CLI
reads values such as `-169/310` as positional arguments. Put options such as
`--out` before `--`.

```sh
python3 sniep5.py --out result.json -- 1 2/5 2/5 -169/310 -9/10
```

This example prints `RESULT SAT R`.

## Entry points and guards

`sniep5.py` takes five rational eigenvalues as integers, fractions or finite decimal strings. It applies the necessary conditions, trace-zero and outer tests, followed in the strict low-trace region by the Z, R and C branches of Theorem 1.1. The R test checks up to 43 sign cells per assignment, including root points. A rational parameter can give a radical matrix. For an algebraic parameter the defining polynomial, isolating interval, allocation and choice of quadratic root specify the witness.

`core_solver.py` takes the six descending coefficients of a monic quintic. For example, its input order is `1, -t, e2, -e3, e4, -e5`. It tests Branch C with all seven strict guards, including `B_n - N_n > 0` and `X_n > 0`. Its `UNSAT_TEMPLATE` result concerns Branch C alone.

`weak_fixed_shift.py` is an auxiliary calculation for complementary pairs at a fixed shift. Its input order is `t, e2, e3, e4, e5`. The two weak conditions `B_n - N_n >= 0` and `X_n >= 0` admit the endpoint at which both vanish. This routine and the strict Branch C solver are not interchangeable.

## Projection and certificates

The strict solver tests δ = 0 fibers and the endpoint u = 0 explicitly. It interpolates the degree-251 resultant at 252 distinct shifts. Exact division by the universal multiplicity gives the degree-144 quotient. The original equations and all seven guards decide admissibility on each fiber. When available, 221 regular specializations determine the linear subresultant using the degree bounds 220 and 219 for its constant and linear coefficients. A nonzero linear coefficient yields the common root as an exact rational function of the shift. Degenerate fibers and unresolved interval signs use the polynomial gcd and exact Hermite–Tarski sign counts.

A positive count certifies existence. Isolating and exporting individual witnesses for general real algebraic inputs, and constructing a matrix on the trace-zero or Z branch, remain extensions.

## Reproducing Appendix A

The first two commands above export the accepted Branch C records for the rational list and integer-matrix polynomial. In each accepting record, `u_interval` isolates the shift, and `j_dyadic` stores endpoints as integers with common denominator `2**precision`. The regression rounds those endpoints outward for print and reevaluates the seven original guards on the displayed rational rectangle.

For each example the degree-144 quotient has square-free degree 126. The separate projection obtained by adjoining the cubic δ has square-free degree 129. The selected factor has degree 108 in both cases. Modulo that factor the linear subresultant determines a unique j = N/D. The regression checks the exported ratio and proves divisibility of the two cleared substitutions by exact evaluation and finite differences. No expansion of the degree-108 factor is needed to identify it in the manuscript.

The four assignments use (a, q_s), (a, q_l), (b, q_s), (b, q_l) in that order. For the first example the dispatcher partitions the parameter interval at every sign-polynomial root. For the second example the regression bisects the closed parameter interval and uses rational enclosures for the five eigenvalues. In both cases the convex quadratic has positive minimum wherever its feasible interval is nonempty.

## Regression examples

| Input | Exact outcome |
| --- | --- |
| Rational list `1000, 363, 350, -680, -747` | Centered cubic sum −725520708/25. The four R tests reject 7, 11, 7 and 11 sign cells. Strict C accepts. |
| Monic coefficients `1, -8, -863, 4439, 152046, -1120815` | The centered cubic sum is −16101/25. The four R tests reject 23, 178, 21 and 74 closed intervals on 0 ≤ r ≤ 4. Strict C accepts. |
| Monic coefficients `1, -3, -477, 859, 45720, -202500` | Strict C returns `UNSAT_TEMPLATE`. At u = 0 the weak routine accepts j = 19/2 and reconstructs squared edges (99, 90, 110, 90, 90). |
| Rational δ = 0 control and its translate | The strict solver recovers j = 529/600 at u = 0 and u = 1/100, respectively. |
