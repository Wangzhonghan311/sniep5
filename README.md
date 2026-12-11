# SNIEP₅: A Finite Algebraic Criterion & Zero-Custom-Axiom Lean 4 Formalization

Code and formal verification repository for:
**A finite algebraic criterion for the symmetric nonnegative inverse eigenvalue problem in dimension five**
by Zhonghan Wang (`wangzhonghan0311@gmail.com`).

## 3-Minute Referee Audit (`Audit.lean`)

With Lean 4 (`v4.37.0-rc2`, managed automatically by `elan` via `lean-toolchain`) installed:

```sh
lake exe cache get
lake build Audit
bash check_lean4.sh
```

[Audit.lean](Audit.lean) is a 32-line referee audit entry point that:
1. Checks definitional alignment of `RealizableSpec5` with Mathlib's real symmetric entrywise-nonnegative $5\times 5$ matrix characteristic polynomial;
2. Displays the types of `Sniep5Criterion`, `sniep5_global_criterion`, `sniep5_global_criterion_with_finite_bounds` (combining realizability equivalence, the Branch R $\le 43$-cell / sampling bounds, and the Branch C $\le 144$-pair bound), and the internal first-principles proofs of McDonald–Neumann, Spector's trace-zero theorem, and Loewy–McDonald (2004) Theorem 4;
3. Prints `#print axioms` confirming sole dependence on Lean's standard axioms `{propext, Classical.choice, Quot.sound}` with 0 `sorry`, 0 custom axioms, and no compiler-trust escapes (`native_decide` / `trustCompiler`).

## Repository Structure

- `Audit.lean`: 32-line referee audit entry point.
- `Sniep5.lean`, `Sniep5/` (27 library files, 12,099 lines; 28 files and 12,131 lines including `Audit.lean`): Complete zero-custom-axiom Lean 4 + Mathlib formalization (`lake-manifest.json` pins Mathlib `4ff82958b7858075a295783dd7afde928a214438`).
- `check_lean4.sh`: Builds `Sniep5` and `Audit` with warnings as errors (`5713` jobs), scans for forbidden tokens and custom axioms, and audits 241 `#print axioms` entries in `Sniep5/Verification.lean` plus 5 headline entries in `Audit.lean`.
- `verify_algebra.py`: 381 exact rational SymPy algebraic identity checks.
- `solver/`: Exact rational dispatcher (`sniep5.py`), strict Branch C algebraic solver (`core_solver.py`), exact Node exterior constructor (`exterior_exact.js`), and full regression suite (`regression.py`).
- `paper/`: Signed 28-page preprint PDF and pure-ASCII LaTeX source (`manuscript.tex`).

## Symbolic & Exact Solver Verification

```sh
python3 -m pip install -r requirements.txt
python3 -O verify_algebra.py
(cd solver && node exterior_exact.js)
(cd solver && OMP_NUM_THREADS=1 python3 regression.py)
```
