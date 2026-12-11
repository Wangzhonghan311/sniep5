# SNIEP₅

Lean 4 formalization and reproducibility materials for Zhonghan Wang's preprint
*A finite algebraic criterion for the symmetric nonnegative inverse eigenvalue problem in dimension five*.

[Preprint and archive](https://doi.org/10.5281/zenodo.25075851) · [v2.0.0 release](https://github.com/Wangzhonghan311/sniep5/releases/tag/v2.0.0) · [CI results](https://github.com/Wangzhonghan311/sniep5/actions)

The paper gives necessary and sufficient conditions for five real numbers to be
the spectrum of a real symmetric entrywise nonnegative matrix. The Lean proof
covers the global criterion, including the bounds of 43 sign cells per
reflection assignment and 144 admissible parameter pairs in the non-reflection
test. The main theorems depend only on `propext`, `Classical.choice`, and
`Quot.sound`.

## Reproduce the Lean audit

With `elan` installed, run the following commands from the repository root.
The Lean toolchain and Mathlib revision are pinned in
[`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).

```sh
lake exe cache get
bash check_lean4.sh
```

[`Audit.lean`](Audit.lean) prints the statements and axiom dependencies of
the main theorems and the three classical inputs proved in this repository.
The full proof is in [`Sniep5/`](Sniep5), with the global result in
[`GlobalCriterion.lean`](Sniep5/GlobalCriterion.lean).

## Reproduce the exact calculations

The Python checks require SymPy. The exterior construction tests require Node.js.

```sh
python3 -m pip install -r requirements.txt
python3 -O verify_algebra.py
(cd solver && node exterior_exact.js)
(cd solver && OMP_NUM_THREADS=1 python3 regression.py)
```

See the [solver documentation](solver/README.md) for rational inputs and examples.

## Citation

Wang, Zhonghan (2026). *A finite algebraic criterion for the symmetric
nonnegative inverse eigenvalue problem in dimension five*. Version 2.0.0.
Zenodo. [10.5281/zenodo.25075851](https://doi.org/10.5281/zenodo.25075851).

[Licenses](LICENSE)
