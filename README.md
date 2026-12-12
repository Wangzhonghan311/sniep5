# SNIEP₅

Lean 4 formalization and reproducibility materials for Zhonghan Wang's preprint
*A finite algebraic criterion for the symmetric nonnegative inverse eigenvalue problem in dimension five*.

[Preprint and archive](https://doi.org/10.5281/zenodo.25075851) · [v2.0.0 release](https://github.com/Wangzhonghan311/sniep5/releases/tag/v2.0.0) · [v2.0.0 CI](https://github.com/Wangzhonghan311/sniep5/actions/runs/48691931501)

The paper gives necessary and sufficient conditions for five real numbers to be
the spectrum of a real symmetric entrywise nonnegative matrix. The Lean proof
covers the global criterion, including the bounds of 43 sign cells per
reflection assignment and 144 admissible parameter pairs in the non-reflection
test. The main theorems depend only on `propext`, `Classical.choice`, and
`Quot.sound`.

## Palomar submission

[`Challenge.lean`](Challenge.lean) imports only Mathlib. It states the global
criterion, the combined finite bounds, the reflection partition theorem, and
the three classical results. [`Solution.lean`](Solution.lean) proves all six
declarations. [`comparator.json`](comparator.json) lists their names and the
three permitted axioms. [`formalization.yaml`](formalization.yaml) records
the sources, scope, and production account.

Both `Sniep5.Palomar.reflection_cells_43` and the combined theorem use
`ReflectionCells43`. For each of the four assignments at nonnegative trace,
the interval `[0, τ/2]` is partitioned into at most 43 nonempty, pairwise
disjoint singletons and open intervals. On each cell, the test is constant
and each of the eight polynomials listed in `AssignmentPolys` has constant
sign, including the zero case. The same partition admits a set of at most
43 samples containing exactly one point per cell. A passing real value
exists if and only if a sampled point passes.

The basic spectrum and test definitions are in
[`Sniep5/Statement.lean`](Sniep5/Statement.lean). The reflection proof uses
`cells_spec`, `cells_sign_invariant`, `cells_signTest_invariant`, and
`representative_sampling_43` in [`Sniep5/BranchRCells.lean`](Sniep5/BranchRCells.lean).
Lean checks by definitional equality that the eight displayed polynomials
are the ones used in that proof. The sampling theorem is existential over
the reals. It does not verify the executable root-isolation code.

On this branch, `lake build` builds the library, Challenge, Solution, and Audit.
`bash check_lean4.sh` runs the warning-free build and checks the library's 241
axiom reports plus all 12 reports in `Audit.lean`, including the six Solution
proofs. On Linux with Bubblewrap, run `lake comparator` to compare the six
statements and replay their proofs with the pinned Lean toolchain.

## Reproduce v2.0.0

This release corresponds to Zenodo DOI `10.5281/zenodo.25075851` and Git tag
`v2.0.0` (`abf426a757ac9c5b76e269ff63768b985b204bc5`).
The commands below use a Bash-compatible shell on macOS or Linux.

```sh
git clone --branch v2.0.0 https://github.com/Wangzhonghan311/sniep5.git sniep5-v2.0.0
cd sniep5-v2.0.0
```

You can also extract `sniep5_reproducibility_and_lean4_v2.0.0.zip` from
[Zenodo](https://doi.org/10.5281/zenodo.25075851). In that layout the Lean project
is under `sniep5-v2.0.0/lean4/` and the exact checks are at the extracted root.
The GitHub release also provides a Lean-only ZIP that extracts to
`sniep5_lean4/`. Use the Git checkout or the full Zenodo archive to run the solver.

### Lean 4 audit

Install [elan](https://github.com/leanprover/elan) and make sure `lake` is on
`PATH`. A standard elan installation puts it in `$HOME/.elan/bin`. This step
also needs Git, Bash, and Python 3. Run from the directory containing
`lean-toolchain` and `Audit.lean`.

```sh
lake exe cache get
bash check_lean4.sh
```

The first run fetches Lean `v4.37.0-rc2` and the pinned Mathlib dependencies.
Allow several gigabytes for the downloaded Mathlib cache and build files.
The pins are in [`lean-toolchain`](lean-toolchain) and
[`lake-manifest.json`](lake-manifest.json). The script builds the project, scans
for trust escapes, and checks the axiom lists of 241
declarations plus the five theorems in the audit entry point. To print the five
statements and their axiom dependencies after the build, run:

```sh
lake env lean Audit.lean
```

The expected dependency list is limited to `propext`, `Classical.choice`, and
`Quot.sound`. See [`Audit.lean`](Audit.lean) and
[`GlobalCriterion.lean`](Sniep5/GlobalCriterion.lean) for the statements.

### Exact algebra and rational-spectrum regression

For the same environment as the release CI, use Python 3.12 with `venv` and
Node.js 20. Run this block from the Git checkout root or the Zenodo archive
root, where `requirements.txt` and `verify_algebra.py` are located. From the
Zenodo `lean4/` directory, run `cd ..` first.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 -O verify_algebra.py
(cd solver && node exterior_exact.js)
(cd solver && OMP_NUM_THREADS=1 python3 regression.py)
```

The exact identity check prints `ALL 381 EXACT IDENTITY CHECKS PASS`. The solver
scripts finish with exit status 0 and report the regression results. The full
regression includes exact root isolation and takes longer than the identity
check. See the [solver documentation](solver/README.md) for individual examples.

## Citation

Wang, Zhonghan (2026). *A finite algebraic criterion for the symmetric
nonnegative inverse eigenvalue problem in dimension five*. Version 2.0.0.
Zenodo. [10.5281/zenodo.25075851](https://doi.org/10.5281/zenodo.25075851).

## Licenses

The Lean formalization and the Python and JavaScript code are licensed under
[Apache-2.0](LICENSE). The manuscript in `paper/` is licensed under
[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
