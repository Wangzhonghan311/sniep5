# Fixed-trace SNIEP5 registration

[Author’s preprint](https://doi.org/10.5281/zenodo.25387528) · [Release with both proof routes and solvers](https://github.com/Wangzhonghan311/sniep5/releases/tag/v3.0.0)

The registry interface in Challenge.lean imports only Mathlib and contains four deliberate statement placeholders. Solution.lean imports the proved development and has no dependency on Challenge. The solution and proof modules are byte-identical to the fixed-trace proof release. The release itself uses a closed specification without placeholders.

Run `lake exe cache get`, `bash check_lean4.sh`, then `bash compare.sh` in a supported Comparator environment. The second command checks the dependency reports for 547 declarations. Comparator checks the equivalence, both bounds and their conjunction.

The previous common-shift proof remains available at [the registered commit](https://github.com/Wangzhonghan311/sniep5/tree/a44fc8ddff0a170177a77650112c890de852232b). The two parameterizations differ.
