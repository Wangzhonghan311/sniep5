# SNIEP₅ · Two criteria and their rational implementations

Start in this directory after extraction. The two Lean projects must be built in separate directories because their module names overlap. Both pin Lean 4.37.0-rc2 and Mathlib `4ff82958b7858075a295783dd7afde928a214438`. Install elan, Git, Node.js and Python 3.12 first. The commands below use Bash and SymPy 1.14.0. Dependency downloads require network access or caches. To check file integrity on Linux, substitute `sha256sum -c SHA256SUMS` for the first command.

```sh
shasum -a 256 -c SHA256SUMS
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r fixed-trace/requirements.txt
bash reproduce.sh paired
```

The paired check runs the common-shift dispatcher and the reduced fixed-trace solver directly on identical rational inputs. A row lists the zero-based index, spectrum, common-shift decision and branch, then fixed-trace decision and branch. Other lines are progress messages from the common-shift solver. The script exits on any unexpected decision, including UNKNOWN. Rows 0–10 come from the earlier comparison set. The slower, optional command `python3 -I -B crosscheck.py --extended` adds three more rows. Rows 11 and 12 straddle the same threshold using exact decimal strings. Row 13 exercises the Node.js exterior construction. Branch names need not agree. The fixed-trace labels (1), (14) and (19) denote initial screens, reflection and the pair test in the original derivation. Section numbers in upstream code refer to the corresponding earlier texts.

## Additional checks

```sh
bash reproduce.sh common
bash reproduce.sh fixed
bash reproduce.sh reference
bash reproduce.sh scan
(cd common-shift/lean4 && lake exe cache get)
(cd fixed-trace/formal && lake exe cache get)
bash reproduce.sh lean
```

- `common` runs the original identity, exterior and regression checks. `fixed` runs the symbolic, regression, boundary and certificate checks, including deliberate corruption of three fields. `reference` repeats the older 11-row comparison against the unreduced degree-98 code. These sets overlap.
- `scan` checks the fixed-trace source and aligns nine definition blocks. `lean` runs both original build and audit scripts. Start with [the common-shift audit](common-shift/lean4/Audit.lean) and [the fixed-trace specification](fixed-trace/formal/Challenge.lean). The main declarations are `Sniep5.sniep5_global_criterion_with_finite_bounds` and `Persistent.sniep5`. See [the formal notes](fixed-trace/formal/README.md) for optional comparator checks.
- For one rational spectrum, run the following commands in the activated environment.

```sh
python3 -B common-shift/solver/sniep5.py --out common.json -- 1000 363 350 -680 -747
python3 -B fixed-trace/solver/criterion.py 1000 363 350 -680 -747 > fixed.json
python3 -B fixed-trace/solver/check_certificate.py fixed.json
```

## Provenance and interpretation

The common-shift source is from Zhonghan Wang, [Zenodo v2.0.0](https://doi.org/10.5281/zenodo.25075851). Its Lean files, solver, requirements and algebra verifier match [Git v2.0.0](https://github.com/Wangzhonghan311/sniep5/tree/abf426a757ac9c5b76e269ff63768b985b204bc5) byte for byte. The license notice comes from that tag. The archive's verification summary and shell driver are retained. The fixed-trace source is from the local 1.0.0-rc2 distribution. Its Lean project still declares 1.0.0-rc1 because the formal code was unchanged. Both sets retain the original source bytes. The local archive hashes and comparison counts are in [the provenance record](receipts/provenance.txt). Manuscripts and binary dependencies are omitted. This bundle makes no new license grant.

The fixed-trace proof uses parts of the later [common-shift development](https://github.com/Wangzhonghan311/sniep5/tree/a44fc8ddff0a170177a77650112c890de852232b). [The reuse map](fixed-trace/docs/reuse.md) identifies shared results and adaptations. Both programs use SymPy. Neither program is extracted from Lean. Finite agreement tests cannot establish either theorem. Acceptance need not return a realizing matrix.

[The original common-shift summary](common-shift/verification.txt) and [fixed-trace build log](fixed-trace/evidence/lean) are historical Lean evidence. The latter records the unchanged rc1 build. No new Lean build was performed when assembling this supplement. The scripts in this directory allow a fresh build. The current local runs are recorded separately in `receipts/`. Timings are incidental and machine dependent.
