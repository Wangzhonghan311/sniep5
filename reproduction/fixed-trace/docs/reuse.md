# Reuse boundary

The earlier common-shift project at commit `a44fc8ddff0a170177a77650112c890de852232b` is the source of the Sniep5 subtree, the legacy solver and components of the scanner. Its Apache 2.0 text is retained at formal/LICENSE. Respect existing rights in all earlier materials. No disposition of new rights is made here.

The table describes reuse in the total theorem. The accompanying dependency trace lists individual constants including internal names. Byte comparisons to the supplied snapshot are in baseline.tsv.

| Earlier module | Role |
|---|---|
| Statement | Matrix, spectrum, ordering, trace and scalar reflection formulas. The old global decision predicate has no role in the new criterion. |
| Spectrum | Characteristic polynomial and trace identities. |
| Fiedler | Coupling and outer-region sufficiency. |
| OuterAndShift | Two-by-two polynomial, coupling polynomial and hard-region signs. The fixed-trace proof does not assume the earlier shift algorithm. |
| McDonaldNeumann | Necessary inequality, orthogonality and eigenvector results. Selected local declarations exposed. |
| SpectorZeroTrace | Trace-zero characterization. |
| SecondOrderPositivity | Separation, orthogonal compactness, commuting certificate, positivity and perturbation estimates. The local copy strengthens the conjugation jet with convergence to the identity and proves affine_tangent, affine_rise and simultaneous_second for the new argument. |
| HPatternExclusion | Rayleigh compression tools, edge bounds and the commuting equations. Local declarations exposed. The final path inequality and its use are proved in Persistent. |
| LoewyMcDonaldGraphs | Positive spanning cycle, permutations, graph cover and frame identities. |
| LoewyMcDonaldMatching | Exclusion of matching supports with a positive matrix diagonal. |
| LoewyMcDonaldPath | Short disconnected path cases. The spanning path is treated separately by Frame.full in Persistent/Cycle. |
| BranchRSufficiency | Even and odd block calculations and branchR_sufficiency specialized at trace 1 with both parameters j. ReflectMatrix verifies the new equation and all hypotheses before reuse. |
| BranchCSufficiency | cycle5, its determinant and characteristic polynomial. No old non-reflection criterion is invoked. |
| CoreIdentities, HAndQ0Identities, ProjectionMod7 | Transitive imports. No declaration from these modules was reached by the total-theorem project trace. In particular the modular order-31 determinant is unused. |

Additional adapted arguments include the cycle coordinates in Pentagon from CycleNecessityQ0, the two-block assignment in Odd from CycleNecessity, and evaluation, Vandermonde and finite summation methods in Nodes and Count from ProjectionBound. These adaptations keep proof techniques. The new elimination formulas, degree-98 calculation, reduction and simultaneous multiplicity bound concern different polynomials.

The two raw98 copies preserve the supplied rational program. The degree-45 version adds exact divisions, transcript generation and a JSON interface. The supplied verification and review scripts are included or adapted for local execution. The original-coordinate fourth-order calculation, translated coefficient checks, comparison harness, certificate replay and boundary cross-check are recorded separately. The legacy solver directory preserves the original source layout for comparison.
