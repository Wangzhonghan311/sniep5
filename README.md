# SNIEP₅ · v3.0.0

**A fixed-trace criterion for the symmetric nonnegative inverse eigenvalue problem of order five**
Zhonghan Wang · 18 December 2026 · Author's preprint

[Paper](paper/v3/SNIEP5_Fixed_Trace_Preprint_v3.0.0.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25387528) · [Online solver](https://wangzhonghan311.github.io/sniep5/) · [Release](https://github.com/Wangzhonghan311/sniep5/releases/tag/v3.0.0)

The criterion covers arbitrary real spectra of length five, including repeated entries. In the positive low-trace region, the fixed-trace proof uses at most **16** distinct reflection candidates and **45** admissible pairs in the second test. The two tests can overlap. The second bound counts distinct pairs even when their projections coincide.

| Proof | Sylvester order | Bound on admissible pairs in its own parametrization |
| --- | ---: | ---: |
| [Common shift](https://doi.org/10.5281/zenodo.25075851) | 31 | 144 |
| [Fixed trace](https://doi.org/10.5281/zenodo.25387528) | 11 | 45 |

## Verify the result

Read the [statement](reproduction/fixed-trace/formal/Challenge.lean), [solution](reproduction/fixed-trace/formal/Solution.lean) and [reuse map](reproduction/fixed-trace/docs/reuse.md). The theorem `Persistent.sniep5` combines the equivalence and both finite bounds. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The Python implementations work on rational inputs and are tested separately.

Follow the [two-project instructions](reproduction/README.md) for dependencies, certificates, symbolic checks and paired regression tests. From the extracted archive or repository root, with elan, Python 3.12, Node.js and Git installed, run:

```sh
cd reproduction
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r fixed-trace/requirements.txt
bash reproduce.sh paired
bash reproduce.sh fixed
(cd fixed-trace/formal && lake exe cache get && bash check_lean4.sh)
```

To rebuild the submitted author's manuscript with Tectonic, run `bash paper/v3/build.sh` from the root. It fetches the third-party Interact class v1.05 from a pinned source and verifies its SHA-256. The PDF and source preserve the author's disclosure verbatim.

## History and licensing

The [first record](https://doi.org/10.5281/zenodo.25064868) and [v2.0.0](https://doi.org/10.5281/zenodo.25075851) remain citable in the [same Zenodo series](https://doi.org/10.5281/zenodo.25064867). The proof developments share results as documented above. Manuscript © 2026 Zhonghan Wang, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is distributed under [Apache 2.0](LICENSE).

The root Lean project, solver directory and original manuscript below retain the common-shift interface for existing users. Use the paths above for v3.

---

## Historical v2 instructions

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

[Licenses](LICENSE)
