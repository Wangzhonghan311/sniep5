module

import Sniep5.BranchCSufficiency
import Sniep5.ProjectionMod7
import Sniep5.HAndQ0Identities

import Sniep5.OuterAndShift
import Sniep5.BranchRSufficiency
import Sniep5.BranchRCells
import Sniep5.Q1Q2Reductions
import Sniep5.SylvesterValuation
import Sniep5.Spectrum
import Sniep5.SecondOrderPositivity
import Sniep5.HPatternExclusion
import Sniep5.CycleNecessityQ0
import Sniep5.CycleNecessity
import Sniep5.SpectorZeroTrace
import Sniep5.LoewyMcDonald
import Sniep5.ClassicalAxioms
import Sniep5.ProjectionBound
import Sniep5.GlobalCriterion

/-! Axiom audit for the algebraic proofs and the classical inputs. -/

#print axioms Sniep5.branchC_sufficiency
#print axioms Sniep5.det_cycle5
#print axioms Sniep5.charpoly_cycle5
#print axioms Sniep5.BranchC.shiftedRealization_charpoly
#print axioms Sniep5.BranchC.flow_sum_left
#print axioms Sniep5.BranchC.flow_sum_right
#print axioms Sniep5.BranchC.edge_difference_product
#print axioms Sniep5.BranchC.product_residual
#print axioms Sniep5.BranchC.second_elimination
#print axioms Sniep5.BranchC.e_guard_identity
#print axioms Sniep5.BranchC.e_guard_iff
#print axioms Sniep5.BranchC.e_guard_weak_endpoint
#print axioms Sniep5.BranchC.weak_endpoint_iff
#print axioms Sniep5.BranchC.center_e2
#print axioms Sniep5.BranchC.center_e3
#print axioms Sniep5.BranchC.center_e4
#print axioms Sniep5.BranchC.center_e5_pre_elimination
#print axioms Sniep5.BranchC.center_e5_elimination
#print axioms Sniep5.BranchC.center_e5_iff
#print axioms Sniep5.BranchC.cycle_product_ac
#print axioms Sniep5.BranchC.forward_reconstruction
#print axioms Sniep5.BranchC.reconstruction_K_identity
#print axioms Sniep5.BranchC.e_margin
#print axioms Sniep5.BranchC.product_bracket
#print axioms Sniep5.BranchC.J_decomposition

#print axioms Sniep5.Projection.HnMod7_expansion
#print axioms Sniep5.Projection.KnMod7_expansion
#print axioms Sniep5.Projection.sylvesterMod7_det
#print axioms Sniep5.Projection.sylvesterMod7_det_ne_zero
#print axioms Sniep5.Projection.Hn_trace_factor
#print axioms Sniep5.Projection.Kn_trace_factor
#print axioms Sniep5.Projection.shift_coefficients
#print axioms Sniep5.Projection.delta_shift_expansion

#print axioms Sniep5.H_factorization
#print axioms Sniep5.H_zero_diagonal_det
#print axioms Sniep5.H_reflection_bound
#print axioms Sniep5.H_reflection_bound_pos
#print axioms Sniep5.q0_principal_minor
#print axioms Sniep5.q0_principal_minor_pos
#print axioms Sniep5.q0_exception_02_det
#print axioms Sniep5.q0_exception_012_det
#print axioms Sniep5.q0_exception_013_det
#print axioms Sniep5.q0_exception_0123_det
#print axioms Sniep5.q0_exception_02_neg
#print axioms Sniep5.q0_exception_012_neg
#print axioms Sniep5.q0_exception_013_neg
#print axioms Sniep5.q0_exception_0123_neg

#print axioms Sniep5.u1_barycentric
#print axioms Sniep5.strict_low_trace_signs
#print axioms Sniep5.symmetric2_charpoly
#print axioms Sniep5.fiedler_block_charpoly

#print axioms Sniep5.reflect5_isSymm
#print axioms Sniep5.reflect5_nonneg
#print axioms Sniep5.P_refl_orthogonal
#print axioms Sniep5.reflect5_block_diagonal
#print axioms Sniep5.charpoly_orthogonal_conj
#print axioms Sniep5.charpoly_submatrix_equiv
#print axioms Sniep5.reflect5_charpoly_blocks
#print axioms Sniep5.tridiagonal3_charpoly
#print axioms Sniep5.branchR_left_endpoint
#print axioms Sniep5.branchR_sufficiency

#print axioms Sniep5.BranchR.SignTest_iff_polys
#print axioms Sniep5.BranchR.signPolys_degree_sum_le
#print axioms Sniep5.BranchR.mem_critSet
#print axioms Sniep5.BranchR.critSet_finite
#print axioms Sniep5.BranchR.critSet_ncard_le
#print axioms Sniep5.BranchR.cells_length_le
#print axioms Sniep5.BranchR.cells_partition
#print axioms Sniep5.BranchR.cells_zero_trace
#print axioms Sniep5.BranchR.cells_sign_invariant
#print axioms Sniep5.BranchR.cells_signTest_invariant
#print axioms Sniep5.BranchR.sign_cells_43
#print axioms Sniep5.BranchR.finite_sampling_43
#print axioms Sniep5.branchRCondition_iff_exists_assignment
#print axioms Sniep5.branchR_assignment_cells
#print axioms Sniep5.branchR_finite_sampling
#print axioms Sniep5.branchR_criterion_cells_43

#print axioms Sniep5.q1_forces_reflection
#print axioms Sniep5.q2nonadj_chart_identities
#print axioms Sniep5.q2nonadj_neg_trace
#print axioms Sniep5.Q2Adjacent.Q_orth_eq_rotation_mul_perm
#print axioms Sniep5.Q2Adjacent.Q_orth_orthogonal
#print axioms Sniep5.Q2Adjacent.q2adj_gamma0_orth
#print axioms Sniep5.Q2Adjacent.q2adj_missing_edge_charpoly
#print axioms Sniep5.one_diag_forces_reflection
#print axioms Sniep5.twononadj_v0_charpoly

#print axioms Sniep5.projection_degree_arithmetic
#print axioms Sniep5.quotient_degree_arithmetic
#print axioms Sniep5.subresultant_degree_arithmetic
#print axioms Sniep5.delta_deriv_pos
#print axioms Sniep5.shiftedDelta_hasDerivAt
#print axioms Sniep5.delta_strictMonoOn
#print axioms Sniep5.sylvester_exponent_identity
#print axioms Sniep5.sylvester_exponent_4_7
#print axioms Sniep5.Sylvester.coeffWeight_dvd
#print axioms Sniep5.Sylvester.sylvester_scaling
#print axioms Sniep5.Sylvester.scaledSylvester_supported
#print axioms Sniep5.Sylvester.sylvester_scaling_det
#print axioms Sniep5.Sylvester.dvd_det_of_supported
#print axioms Sniep5.sylvester_valuation_4_7

#print axioms Sniep5.HasSpectrum5.trace_eq
#print axioms Sniep5.inU1_iff_barycentric
#print axioms Sniep5.BranchR.SignTest.exists_root
#print axioms Sniep5.BranchRCondition.realizable
#print axioms Sniep5.BranchC.PolynomialTest.reconstruction
#print axioms Sniep5.BranchCCondition.realizable

#print axioms Sniep5.mcdonald_neumann_ineq
#print axioms Sniep5.mcdonald_neumann_ineq_proved
#print axioms Sniep5.spector_zero_trace_iff_proved
#print axioms Sniep5.spector_zero_trace_iff
#print axioms Sniep5.LoewyMcDonald.positive_five_cycle
#print axioms Sniep5.LoewyMcDonald.irreducible_of_third_gt_trace
#print axioms Sniep5.LoewyMcDonald.third_le_trace_of_reducible
#print axioms Sniep5.loewy_mcdonald_2004_thm4_proved
#print axioms Sniep5.loewy_mcdonald_2004_thm4

/-! Section 3 and the Perron bound. -/

#print axioms Sniep5.HasSpectrum5.orthogonal_diagonalization
#print axioms Sniep5.shiftSpectrum_charpoly
#print axioms Sniep5.HasSpectrum5.smul
#print axioms Sniep5.IsSymmNonneg5.smul
#print axioms Sniep5.RealizableSpec5.smul_pos
#print axioms Sniep5.RealizableSpec5.abs_le_perron
#print axioms Sniep5.RealizableSpec5.perron
#print axioms Sniep5.strictly_positive_not_extreme
#print axioms Sniep5.strictly_positive_interior
#print axioms Sniep5.isCompact_realizationFiber
#print axioms Sniep5.maximal_shift
#print axioms Sniep5.maximal_shift_normalization
#print axioms Sniep5.trace_mul_zeroProj
#print axioms Sniep5.mem_commutator_image_iff
#print axioms Sniep5.mem_commutator_image_iff_trace_eq_zero
#print axioms Sniep5.commuting_of_annihilates
#print axioms Sniep5.complementary_certificate
#print axioms Sniep5.second_order_positivity
#print axioms Sniep5.HasPositiveConjugate.exists_isospectral
#print axioms Sniep5.HasPositiveConjugate.not_extreme

/-! Proposition 4.1 and its spectral bounds. -/

#print axioms Sniep5.ZeroPatternH.exists_stdH
#print axioms Sniep5.card_le_of_rayleigh_lt_of_diagonalization
#print axioms Sniep5.card_eigenvalues_lt_compression_le_of_diagonalization
#print axioms Sniep5.HasSpectrum5.third_lt_of_rayleigh_lt
#print axioms Sniep5.HasSpectrum5.third_le_of_compression
#print axioms Sniep5.HasSpectrum5.third_le_add_diagonal
#print axioms Sniep5.stdH_excludes_strict_low_trace
#print axioms Sniep5.zeroPatternH_not_extreme

/-! Section 5. Complementary cycles. -/

#print axioms Sniep5.stdCycle5_isSymm
#print axioms Sniep5.stdCycle5_nonneg
#print axioms Sniep5.ZeroPatternC.exists_stdCycle5
#print axioms Sniep5.stdCycle5_certificate_order
#print axioms Sniep5.cycle5_certificate_shape
#print axioms Sniep5.cycle5_certificate_chords
#print axioms Sniep5.cycle5_commutator_equations
#print axioms Sniep5.cycle5_flux
#print axioms Sniep5.stdCycle5_rotate
#print axioms Sniep5.reflect_of_parameters
#print axioms Sniep5.IsReflectCycle5.of_submatrix
#print axioms Sniep5.cycle5_q0_common_flux
#print axioms Sniep5.cycle5_q0_affine_square
#print axioms Sniep5.cycle5_q0_charpoly
#print axioms Sniep5.cycle5_q0_cayley_hamilton
#print axioms Sniep5.cycle5_q0_commutant
#print axioms Sniep5.cycle5_q0_kernel
#print axioms Sniep5.q0Principal_indefinite_plane
#print axioms Sniep5.q0Principal_inertia
#print axioms Sniep5.Q0Direction.skew_isSkew
#print axioms Sniep5.Q0Direction.K_isSkew
#print axioms Sniep5.Q0Direction.numerator_tangent
#print axioms Sniep5.Q0Direction.K_tangent
#print axioms Sniep5.Q0Direction.trace_form
#print axioms Sniep5.Q0Direction.negative_under_one_constraint
#print axioms Sniep5.Q0Direction.feasible_single
#print axioms Sniep5.Q0Direction.feasible_two
#print axioms Sniep5.Q0Direction.feasible_02
#print axioms Sniep5.Q0Direction.feasible_012
#print axioms Sniep5.Q0Direction.feasible_013
#print axioms Sniep5.Q0Direction.feasible_0123
#print axioms Sniep5.Q0Direction.rotate_to_canonical
#print axioms Sniep5.Q0Direction.canonical_feasible
#print axioms Sniep5.trace_permute
#print axioms Sniep5.HasPositiveConjugate.of_submatrix
#print axioms Sniep5.chordCycle5_rotate
#print axioms Sniep5.nonzero_permute
#print axioms Sniep5.commute_permute
#print axioms Sniep5.cycle5_q0_positive
#print axioms Sniep5.cycle5_q0_not_extreme
#print axioms Sniep5.cycle5_q1_reflect
#print axioms Sniep5.Q2Nonadjacent.kernel
#print axioms Sniep5.Q2Nonadjacent.direction_tangent
#print axioms Sniep5.Q2Nonadjacent.positive_normalized_chart
#print axioms Sniep5.Q2Nonadjacent.equations
#print axioms Sniep5.Q2Nonadjacent.certificate_edges_pos
#print axioms Sniep5.Q2Nonadjacent.normalized_cases
#print axioms Sniep5.HasPositiveConjugate.of_smul
#print axioms Sniep5.IsReflectCycle5.of_smul
#print axioms Sniep5.Q2Nonadjacent.cycle_cases
#print axioms Sniep5.Q2Adjacent.missingEdge_third_le
#print axioms Sniep5.Q2Adjacent.gamma0_reflection_realization
#print axioms Sniep5.Q2Adjacent.missingEdge_of_commute
#print axioms Sniep5.Q2Adjacent.reflection_of_equal_parameters
#print axioms Sniep5.Q2Adjacent.missing_single_reflect
#print axioms Sniep5.Q2Adjacent.block_positive
#print axioms Sniep5.ReflectRealizes.of_smul
#print axioms Sniep5.Q2Adjacent.complete_normalized
#print axioms Sniep5.Q2Adjacent.cycle_cases
#print axioms Sniep5.stdCycle5_at_most_two_cert_diag
#print axioms Sniep5.cycle5_at_most_two_cert_diag
#print axioms Sniep5.cycle5_positive_diagonal_count

/-! Sections 6–8. Extreme cycle necessity. -/

#print axioms Sniep5.one_diag
#print axioms Sniep5.twoadj
#print axioms Sniep5.twononadj
#print axioms Sniep5.BranchC.Hypotheses.polynomialTest
#print axioms Sniep5.BranchR.SignTest.of_root
#print axioms Sniep5.reflection_cycle_implies_branchR
#print axioms Sniep5.ReflectRealizes.shift_add
#print axioms Sniep5.cycle5_extreme_necessity

/-! Sections 2, 9 and 10. Projection, outer construction and the global criterion. -/

#print axioms Sniep5.Hpoly_degree
#print axioms Sniep5.Kpoly_degree
#print axioms Sniep5.Hpoly_leadingCoeff
#print axioms Sniep5.Kpoly_leadingCoeff
#print axioms Sniep5.constant_resultant_mod7
#print axioms Sniep5.constant_resultant_ne_zero
#print axioms Sniep5.R_lam_top
#print axioms Sniep5.R_lam_ne_zero
#print axioms Sniep5.subresultantMinor_map
#print axioms Sniep5.first_subresultant_degree_bound
#print axioms Sniep5.resultant_trace_factor
#print axioms Sniep5.universal_resultant_factors
#print axioms Sniep5.R_lam_factors
#print axioms Sniep5.R_lam_eq_factors_mul
#print axioms Sniep5.S_lam_ne_zero
#print axioms Sniep5.S_lam_natDegree
#print axioms Sniep5.branchC_iff_exists_admissiblePair
#print axioms Sniep5.AdmissiblePair.D0_pos
#print axioms Sniep5.delta_zero_can_be_admissible
#print axioms Sniep5.admissible_fiber_multiplicity
#print axioms Sniep5.admissible_pairs_finite_le_144
#print axioms Sniep5.Fiedler.coupling_charpoly
#print axioms Sniep5.Fiedler.one_positive
#print axioms Sniep5.Fiedler.four_roots
#print axioms Sniep5.outer_sufficiency
#print axioms Sniep5.RealizableSpec5.shift_add
#print axioms Sniep5.sniep5_global_criterion
#print axioms Sniep5.sniep5_global_criterion_with_finite_bounds
