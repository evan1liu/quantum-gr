import QuantumGR.FieldAlgebra
import QuantumGR.Ehrenfest
import QuantumGR.EntropyFirstLaw
import QuantumGR.WeinbergWitten
import QuantumGR.JacobsonAndBianchi
import QuantumGR.DiscreteReggeGaussBonnet
import QuantumGR.LocalUnitaryBlindness
import QuantumGR.DecoherencePointerBounds
import QuantumGR.HorizonThermodynamics
import QuantumGR.HolographicAndADM
import QuantumGR.CosmologyAndCausalSets
import QuantumGR.DarkSectorAndModifiedGR
import QuantumGR.BMVAndSuperfluidBridge
import QuantumGR.PageCurveAndQuantumJeans
import QuantumGR.HolographicQECCAndGrandConvergence
import QuantumGR.LorentzProtectionAndNonlinearRegge
import QuantumGR.PageWoottersAndComplexity
import QuantumGR.AsymptoticSafetyAndWEP
import QuantumGR.SingularityResolutionAndSwampland
import QuantumGR.ComputationalSpacetime
import QuantumGR.SuperdeterministicSpacetime
import QuantumGR.PreBinaryAndDynamicalSD

/-!
# QuantumGR.Audit

Exhaustive axiom audit across EVERY single public theorem in the `QuantumGR`
formal verification suite (590 theorems total: 220 W1 + 37 W2 + 57 W3 + 18 W4 + 20 W5 + 19 W6 + 31 W7 + 19 W8 + 29 W9 + 30 W10 + 20 W11 + 30 W12 + 30 W13 + 30 W14).
Run via:
  `lake env lean QuantumGR/Audit.lean`
Every theorem must depend ONLY on standard Lean axioms (`propext`, `Quot.sound`,
`Classical.choice`) or zero axioms.
-/

-- ============================================================================
-- 1. QuantumGR.FieldAlgebra (154 public theorems)
-- ============================================================================
#print axioms QuantumGR.add_assoc
#print axioms QuantumGR.zero_add
#print axioms QuantumGR.add_left_neg
#print axioms QuantumGR.add_comm
#print axioms QuantumGR.mul_assoc
#print axioms QuantumGR.one_mul
#print axioms QuantumGR.mul_comm
#print axioms QuantumGR.left_distrib
#print axioms QuantumGR.zero_ne_one
#print axioms QuantumGR.one_ne_zero
#print axioms QuantumGR.inv_zero
#print axioms QuantumGR.mul_inv_cancel
#print axioms QuantumGR.sub_eq_add_neg
#print axioms QuantumGR.div_eq_mul_inv
#print axioms QuantumGR.add_zero
#print axioms QuantumGR.add_right_neg
#print axioms QuantumGR.mul_one
#print axioms QuantumGR.right_distrib
#print axioms QuantumGR.inv_mul_cancel
#print axioms QuantumGR.add_left_cancel
#print axioms QuantumGR.add_right_cancel
#print axioms QuantumGR.neg_eq_of_add_eq_zero
#print axioms QuantumGR.neg_zero
#print axioms QuantumGR.neg_neg
#print axioms QuantumGR.neg_add
#print axioms QuantumGR.sub_self
#print axioms QuantumGR.sub_zero
#print axioms QuantumGR.zero_sub
#print axioms QuantumGR.neg_sub
#print axioms QuantumGR.add_sub_cancel
#print axioms QuantumGR.sub_add_cancel
#print axioms QuantumGR.sub_eq_zero_iff
#print axioms QuantumGR.mul_zero
#print axioms QuantumGR.zero_mul
#print axioms QuantumGR.mul_neg
#print axioms QuantumGR.neg_mul
#print axioms QuantumGR.neg_mul_neg
#print axioms QuantumGR.neg_one_mul
#print axioms QuantumGR.mul_sub
#print axioms QuantumGR.sub_mul
#print axioms QuantumGR.mul_left_cancel
#print axioms QuantumGR.mul_right_cancel
#print axioms QuantumGR.mul_eq_zero
#print axioms QuantumGR.mul_ne_zero
#print axioms QuantumGR.inv_ne_zero
#print axioms QuantumGR.inv_one
#print axioms QuantumGR.inv_inv
#print axioms QuantumGR.inv_mul
#print axioms QuantumGR.div_self
#print axioms QuantumGR.div_one
#print axioms QuantumGR.zero_div
#print axioms QuantumGR.div_mul_cancel
#print axioms QuantumGR.mul_div_cancel
#print axioms QuantumGR.mul_div_cancel_left
#print axioms QuantumGR.add_div
#print axioms QuantumGR.sub_div
#print axioms QuantumGR.mul_div_assoc
#print axioms QuantumGR.div_mul_eq_mul_div
#print axioms QuantumGR.div_div
#print axioms QuantumGR.inv_div
#print axioms QuantumGR.one_div
#print axioms QuantumGR.two_eq_one_add_one
#print axioms QuantumGR.ofNat_succ_succ
#print axioms QuantumGR.ofNat_add_one
#print axioms QuantumGR.le_refl
#print axioms QuantumGR.le_trans
#print axioms QuantumGR.le_antisymm
#print axioms QuantumGR.le_total
#print axioms QuantumGR.add_le_add_left
#print axioms QuantumGR.mul_nonneg
#print axioms QuantumGR.lt_iff_le_and_ne
#print axioms QuantumGR.le_of_lt
#print axioms QuantumGR.ne_of_lt
#print axioms QuantumGR.ne_of_gt
#print axioms QuantumGR.lt_irrefl
#print axioms QuantumGR.lt_of_lt_of_le
#print axioms QuantumGR.lt_of_le_of_lt
#print axioms QuantumGR.lt_trans
#print axioms QuantumGR.not_le_of_gt
#print axioms QuantumGR.not_lt_of_ge
#print axioms QuantumGR.lt_or_ge
#print axioms QuantumGR.lt_of_not_ge
#print axioms QuantumGR.le_of_not_gt
#print axioms QuantumGR.lt_trichotomy
#print axioms QuantumGR.add_le_add_right
#print axioms QuantumGR.add_le_add
#print axioms QuantumGR.add_lt_add_left
#print axioms QuantumGR.add_lt_add_right
#print axioms QuantumGR.add_lt_add
#print axioms QuantumGR.le_of_add_le_add_left
#print axioms QuantumGR.le_of_add_le_add_right
#print axioms QuantumGR.neg_le_neg
#print axioms QuantumGR.neg_lt_neg
#print axioms QuantumGR.neg_nonneg_of_nonpos
#print axioms QuantumGR.neg_nonpos_of_nonneg
#print axioms QuantumGR.sub_nonneg
#print axioms QuantumGR.sub_pos
#print axioms QuantumGR.add_nonneg
#print axioms QuantumGR.add_pos
#print axioms QuantumGR.add_pos_of_pos_of_nonneg
#print axioms QuantumGR.add_pos_of_nonneg_of_pos
#print axioms QuantumGR.sq_nonneg
#print axioms QuantumGR.sq_pos_of_ne_zero
#print axioms QuantumGR.zero_le_one
#print axioms QuantumGR.zero_lt_one
#print axioms QuantumGR.zero_lt_two
#print axioms QuantumGR.two_ne_zero
#print axioms QuantumGR.ofNat_pos
#print axioms QuantumGR.ofNat_ne_zero
#print axioms QuantumGR.mul_pos
#print axioms QuantumGR.mul_le_mul_of_nonneg_left
#print axioms QuantumGR.mul_le_mul_of_nonneg_right
#print axioms QuantumGR.mul_lt_mul_of_pos_left
#print axioms QuantumGR.mul_lt_mul_of_pos_right
#print axioms QuantumGR.inv_pos
#print axioms QuantumGR.inv_nonneg
#print axioms QuantumGR.div_pos
#print axioms QuantumGR.div_nonneg
#print axioms QuantumGR.div_le_div_of_nonneg_right
#print axioms QuantumGR.div_le_iff
#print axioms QuantumGR.le_div_iff
#print axioms QuantumGR.le_of_mul_le_mul_left
#print axioms QuantumGR.abs_of_nonneg
#print axioms QuantumGR.abs_of_nonpos
#print axioms QuantumGR.abs_nonneg
#print axioms QuantumGR.abs_zero
#print axioms QuantumGR.abs_neg
#print axioms QuantumGR.le_abs_self
#print axioms QuantumGR.neg_le_abs_self
#print axioms QuantumGR.abs_le_iff
#print axioms QuantumGR.abs_add_le
#print axioms QuantumGR.abs_mul
#print axioms QuantumGR.RawQ.equiv_refl
#print axioms QuantumGR.RawQ.equiv_symm
#print axioms QuantumGR.RawQ.equiv_trans
#print axioms QuantumGR.Q.orderedField_nonvacuous
#print axioms QuantumGR.finSum_zero_n
#print axioms QuantumGR.finSum_succ
#print axioms QuantumGR.finSum_zero
#print axioms QuantumGR.finSum_congr
#print axioms QuantumGR.finSum_add
#print axioms QuantumGR.finSum_neg
#print axioms QuantumGR.finSum_sub
#print axioms QuantumGR.finSum_mul_left
#print axioms QuantumGR.finSum_mul_right
#print axioms QuantumGR.finSum_swap
#print axioms QuantumGR.finSum_single
#print axioms QuantumGR.finSum_reindex
#print axioms QuantumGR.finSum_nonneg
#print axioms QuantumGR.finSum_le_finSum
#print axioms QuantumGR.finSum_eq_zero_iff_of_nonneg
#print axioms QuantumGR.abs_finSum_le
#print axioms QuantumGR.finSum_sq_nonneg
#print axioms QuantumGR.cauchy_schwarz

-- ============================================================================
-- 2. QuantumGR.Ehrenfest (28 public theorems)
-- ============================================================================
#print axioms QuantumGR.matAdd_comm
#print axioms QuantumGR.matAdd_assoc
#print axioms QuantumGR.matSub_eq_add_neg
#print axioms QuantumGR.matTranspose_transpose
#print axioms QuantumGR.matTrace_transpose
#print axioms QuantumGR.matMul_assoc
#print axioms QuantumGR.matMul_add
#print axioms QuantumGR.matAdd_mul
#print axioms QuantumGR.matMul_sub
#print axioms QuantumGR.matSub_mul
#print axioms QuantumGR.matSmul_mul
#print axioms QuantumGR.matMul_smul
#print axioms QuantumGR.matTranspose_mul
#print axioms QuantumGR.matTrace_add
#print axioms QuantumGR.matTrace_neg
#print axioms QuantumGR.matTrace_sub
#print axioms QuantumGR.matTrace_smul
#print axioms QuantumGR.matTrace_mul_comm
#print axioms QuantumGR.matTrace_comm_zero
#print axioms QuantumGR.comm_antisymm
#print axioms QuantumGR.comm_leibniz
#print axioms QuantumGR.comm_jacobi
#print axioms QuantumGR.expect_unitary_invariance
#print axioms QuantumGR.ehrenfest_heisenberg_identity
#print axioms QuantumGR.variance_nonneg
#print axioms QuantumGR.expect_centered_zero
#print axioms QuantumGR.ehrenfest_geodesic_residual_bound
#print axioms QuantumGR.ehrenfest_geodesic_hbar_sq_bound

-- ============================================================================
-- 3. QuantumGR.EntropyFirstLaw (10 public theorems)
-- ============================================================================
#print axioms QuantumGR.LogModel.log_one
#print axioms QuantumGR.LogModel.log_inv
#print axioms QuantumGR.LogModel.log_div
#print axioms QuantumGR.LogModel.sub_one_div_le_log
#print axioms QuantumGR.modularExpect_self
#print axioms QuantumGR.relative_entropy_eq_modular_minus_entropy
#print axioms QuantumGR.klein_gibbs_nonneg
#print axioms QuantumGR.klein_gibbs_eq_zero_iff
#print axioms QuantumGR.entanglement_first_law_upper_bound
#print axioms QuantumGR.entanglement_first_law_quadratic_bound

-- ============================================================================
-- 4. QuantumGR.JacobsonAndBianchi (7 public theorems)
-- ============================================================================
#print axioms QuantumGR.isNull_iff_quadForm4
#print axioms QuantumGR.jacobson_null_cone_tensor
#print axioms QuantumGR.tensorDiv_add
#print axioms QuantumGR.tensorDiv_smul
#print axioms QuantumGR.tensorDiv_scalar_metric
#print axioms QuantumGR.bianchi_implies_const_lambda
#print axioms QuantumGR.discrete_divergence_sum_zero

-- ============================================================================
-- 5. QuantumGR.WeinbergWitten (21 public theorems)
-- ============================================================================
#print axioms QuantumGR.ComplexPair.ext_iff
#print axioms QuantumGR.ComplexPair.sub_self
#print axioms QuantumGR.ComplexPair.sub_eq_zero_iff
#print axioms QuantumGR.ComplexPair.sub_mul
#print axioms QuantumGR.ComplexPair.normSq_mul
#print axioms QuantumGR.ComplexPair.normSq_eq_zero_iff
#print axioms QuantumGR.ComplexPair.mul_eq_zero_iff
#print axioms QuantumGR.ComplexPair.eigenspace_orthogonality
#print axioms QuantumGR.ComplexPair.mul_comm
#print axioms QuantumGR.ComplexPair.mul_assoc
#print axioms QuantumGR.ComplexPair.one_mul
#print axioms QuantumGR.ComplexPair.mul_one
#print axioms QuantumGR.ComplexPair.mul_conj
#print axioms QuantumGR.ComplexPair.npow_add
#print axioms QuantumGR.ComplexPair.npow_mul_conj_npow
#print axioms QuantumGR.ComplexPair.zpow_add
#print axioms QuantumGR.rot345_normSq
#print axioms QuantumGR.rot345_zpow_ne_one
#print axioms QuantumGR.rot345_zpow_injective
#print axioms QuantumGR.weinberg_witten_helicity_obstruction
#print axioms QuantumGR.weinberg_witten_general_so2

-- ============================================================================
-- 6. QuantumGR.DiscreteReggeGaussBonnet (11 public theorems — Wave 2)
-- ============================================================================
#print axioms QuantumGR.ofNat_add
#print axioms QuantumGR.ofNat_mul
#print axioms QuantumGR.finSum_const
#print axioms QuantumGR.sum_vertexAngleSum_eq_sum_triangleAngles
#print axioms QuantumGR.discrete_gauss_bonnet_triangulation
#print axioms QuantumGR.triangle_angle_sum_of_pointwise
#print axioms QuantumGR.torus_regge_deficit_sum_zero
#print axioms QuantumGR.torus_grid_regge_deficit_sum_zero
#print axioms QuantumGR.rnc_area_deficit_coeff
#print axioms QuantumGR.chm_modular_radial_coeff
#print axioms QuantumGR.jacobson_ddim_prefactor_cancellation

-- ============================================================================
-- 7. QuantumGR.LocalUnitaryBlindness (13 public theorems — Wave 2)
-- ============================================================================
#print axioms QuantumGR.matMul_one
#print axioms QuantumGR.one_matMul
#print axioms QuantumGR.matPow_conj_succ
#print axioms QuantumGR.matTrace_pow_conj_invariant
#print axioms QuantumGR.shannonEntropy_perm_invariant
#print axioms QuantumGR.mutual_info_invariant_under_local_unitary
#print axioms QuantumGR.mutual_info_spectral_perm_invariant
#print axioms QuantumGR.swap2_involutive
#print axioms QuantumGR.bitFlipU_transpose
#print axioms QuantumGR.bitFlipU_unitary
#print axioms QuantumGR.bitFlip_rho1_eq
#print axioms QuantumGR.local_unitary_blindness_counterexample
#print axioms QuantumGR.no_mi_only_einstein_map

-- ============================================================================
-- 8. QuantumGR.DecoherencePointerBounds (13 public theorems — Wave 2)
-- ============================================================================
#print axioms QuantumGR.fpow_zero
#print axioms QuantumGR.fpow_succ
#print axioms QuantumGR.fpow_add
#print axioms QuantumGR.fpow_two_mul
#print axioms QuantumGR.fpow_nonneg
#print axioms QuantumGR.fpow_antitone_step
#print axioms QuantumGR.dephasing_diagonal_invariant
#print axioms QuantumGR.dephasing_iter_diagonal_invariant
#print axioms QuantumGR.dephasing_trace_preserving
#print axioms QuantumGR.dephasing_offdiag_contraction
#print axioms QuantumGR.dephasing_purity_decay
#print axioms QuantumGR.semiclassical_superposition_gap
#print axioms QuantumGR.convex_branch_superposition_gap

-- ============================================================================
-- 9. QuantumGR.HorizonThermodynamics (20 public theorems — Wave 3)
-- ============================================================================
#print axioms QuantumGR.one_div_lt_one_div_of_pos
#print axioms QuantumGR.A_BH_eq_four_pi_rs_sq
#print axioms QuantumGR.S_BH_eq_area_div_four_G
#print axioms QuantumGR.T_H_eq_kappa_div_two_pi
#print axioms QuantumGR.r_s_pos
#print axioms QuantumGR.A_BH_pos
#print axioms QuantumGR.S_BH_pos
#print axioms QuantumGR.kappa_BH_pos
#print axioms QuantumGR.T_H_pos
#print axioms QuantumGR.L_H_pos
#print axioms QuantumGR.T_H_antitone
#print axioms QuantumGR.first_law_bh_exact_differential
#print axioms QuantumGR.smarr_relation_schwarzschild
#print axioms QuantumGR.hawking_area_theorem_merger
#print axioms QuantumGR.hawking_merger_radiation_cap
#print axioms QuantumGR.hawking_equal_mass_merger_cap
#print axioms QuantumGR.hawking_equal_mass_efficiency_lt_three_tenths
#print axioms QuantumGR.hawking_classical_gr_temp_vanishes
#print axioms QuantumGR.hawking_classical_gr_flux_vanishes
#print axioms QuantumGR.hawking_classical_gr_joint_limit

-- ============================================================================
-- 10. QuantumGR.HolographicAndADM (18 public theorems — Wave 3)
-- ============================================================================
#print axioms QuantumGR.fpow_pos
#print axioms QuantumGR.finSum_pos_of_pos
#print axioms QuantumGR.M_ADM_pos
#print axioms QuantumGR.M_bare_sub_M_ADM_eq
#print axioms QuantumGR.adm_lichnerowicz_binding_energy_negative
#print axioms QuantumGR.adm_lichnerowicz_binding_quantitative_bound
#print axioms QuantumGR.s_BH_BTZ_pos
#print axioms QuantumGR.T00_CFT_pos
#print axioms QuantumGR.btz_cardy_smarr_identity
#print axioms QuantumGR.btz_entanglement_first_law_coeff
#print axioms QuantumGR.btz_cardy_formula_sq
#print axioms QuantumGR.holographic_btz_first_law_identity
#print axioms QuantumGR.disp_deficit_eq
#print axioms QuantumGR.lattice_disp_deficit_100
#print axioms QuantumGR.lattice_disp_deficit_110
#print axioms QuantumGR.lattice_disp_deficit_111
#print axioms QuantumGR.lattice_graviton_ir_dispersion_bound
#print axioms QuantumGR.lattice_disp_deficit_global_bounds

-- ============================================================================
-- 11. QuantumGR.CosmologyAndCausalSets (19 public theorems — Wave 3)
-- ============================================================================
#print axioms QuantumGR.friedmann_hubble_dot_eq
#print axioms QuantumGR.friedmann_continuity_implies_raychaudhuri
#print axioms QuantumGR.de_sitter_constant_hubble
#print axioms QuantumGR.sec_implies_deceleration
#print axioms QuantumGR.cosmological_constant_acceleration
#print axioms QuantumGR.lqc_bounce_hubble_zero
#print axioms QuantumGR.lqc_density_upper_bound
#print axioms QuantumGR.causal_asym
#print axioms QuantumGR.causal_ne_of_prec
#print axioms QuantumGR.alexandrov_monotone
#print axioms QuantumGR.alexandrov_endpoints_excluded
#print axioms QuantumGR.alexandrov_empty_of_not_prec
#print axioms QuantumGR.minkPrec_irrefl
#print axioms QuantumGR.minkPrec_trans
#print axioms QuantumGR.tau_sq_eq_null_product
#print axioms QuantumGR.minkPrec_iff_lightcone
#print axioms QuantumGR.tau_sq_pos_of_minkPrec
#print axioms QuantumGR.mink_twin_paradox_proper_time_sq
#print axioms QuantumGR.mink_reverse_triangle_inequality

-- ============================================================================
-- 12. QuantumGR.DarkSectorAndModifiedGR (18 public theorems — Wave 4)
-- ============================================================================
#print axioms QuantumGR.vacuumStress_contract_eq
#print axioms QuantumGR.unimodular_jacobson_vacuum_blindness
#print axioms QuantumGR.null_cone_flux_shift_invariant
#print axioms QuantumGR.ckn_holographic_density_bound
#print axioms QuantumGR.ckn_holographic_suppression_ratio
#print axioms QuantumGR.verlinde_btfr_fourth_power_law
#print axioms QuantumGR.verlinde_solar_anomaly_sq
#print axioms QuantumGR.N_sur_pos
#print axioms QuantumGR.padmanabhan_desitter_equipartition
#print axioms QuantumGR.padmanabhan_matter_deficit
#print axioms QuantumGR.brans_dicke_gamma_deficit
#print axioms QuantumGR.brans_dicke_gamma_lt_one
#print axioms QuantumGR.fR_unscreened_light_bending_deficit
#print axioms QuantumGR.brans_dicke_converges_to_gr
#print axioms QuantumGR.vainshtein_screening_bounds
#print axioms QuantumGR.soliton_energy_complete_square
#print axioms QuantumGR.soliton_global_minimum_and_bound
#print axioms QuantumGR.soliton_radius_scales_hbar_sq

-- ============================================================================
-- 13. QuantumGR.BMVAndSuperfluidBridge (20 public theorems — Wave 5)
-- ============================================================================
#print axioms QuantumGR.cNormSq_nonneg
#print axioms QuantumGR.cNormSq_eq_zero_iff
#print axioms QuantumGR.cMul_comm
#print axioms QuantumGR.cMul_assoc
#print axioms QuantumGR.cNormSq_mul
#print axioms QuantumGR.concurrenceSq_nonneg
#print axioms QuantumGR.locc_product_state_zero_concurrence
#print axioms QuantumGR.locc_local_phase_preserves_separability
#print axioms QuantumGR.bmv_quantum_phase_concurrence_formula
#print axioms QuantumGR.bmv_nonzero_entanglement_iff
#print axioms QuantumGR.bmv_concurrence_le_one
#print axioms QuantumGR.bmv_maximal_bell_at_pi
#print axioms QuantumGR.oppenheim_reciprocal_bound
#print axioms QuantumGR.oppenheim_sum_sq_bound
#print axioms QuantumGR.oppenheim_linear_sum_bound
#print axioms QuantumGR.oppenheim_experimental_exclusion
#print axioms QuantumGR.superfluid_galaxy_vs_cluster_monotone
#print axioms QuantumGR.traceless_rt_exact_conservation
#print axioms QuantumGR.traceless_rt_phantom_iff
#print axioms QuantumGR.traceless_rt_positive_excess

-- ============================================================================
-- 14. QuantumGR.PageCurveAndQuantumJeans (19 public theorems — Wave 6)
-- ============================================================================
#print axioms QuantumGR.qes_nonneg
#print axioms QuantumGR.qes_zero_start
#print axioms QuantumGR.qes_zero_end_unitary
#print axioms QuantumGR.qes_symmetry
#print axioms QuantumGR.qes_le_hawking
#print axioms QuantumGR.qes_le_half_N
#print axioms QuantumGR.qes_peak_at_half
#print axioms QuantumGR.hawking_post_page_breakdown
#print axioms QuantumGR.echoDelay_pos
#print axioms QuantumGR.echoDelay_strict_mono
#print axioms QuantumGR.echoDelay_diff_eq
#print axioms QuantumGR.echoDelay_classical_gr_limit
#print axioms QuantumGR.jeans_growth_iff
#print axioms QuantumGR.cdm_limit_always_grows
#print axioms QuantumGR.fR_lensing_sigma_invariant
#print axioms QuantumGR.fR_gr_recovery_ir
#print axioms QuantumGR.fR_lensing_over_dyn_eq_inv_mu
#print axioms QuantumGR.fR_mu_bounds
#print axioms QuantumGR.fR_eta_bounds

-- ============================================================================
-- 15. QuantumGR.HolographicQECCAndGrandConvergence (31 public theorems — Wave 7)
-- ============================================================================
#print axioms QuantumGR.harlowRT_wedge_ge_area
#print axioms QuantumGR.harlowRT_wedge_sub_outside
#print axioms QuantumGR.harlowRT_pure_bulk_eq
#print axioms QuantumGR.harlowRT_wedge_strict_mono
#print axioms QuantumGR.wedge_mutual_info_inside
#print axioms QuantumGR.wedge_mutual_info_outside
#print axioms QuantumGR.wedge_mutual_info_jump
#print axioms QuantumGR.complementary_recovery_sum
#print axioms QuantumGR.bulk_entropy_diff_uv_finite
#print axioms QuantumGR.qeccStep_nonneg
#print axioms QuantumGR.qeccStep_pos
#print axioms QuantumGR.qeccStep_fixed_zero
#print axioms QuantumGR.qeccStep_fixed_threshold
#print axioms QuantumGR.qeccStep_subthreshold_contracts
#print axioms QuantumGR.qeccStep_superthreshold_expands
#print axioms QuantumGR.qeccStep_mono
#print axioms QuantumGR.qeccIter_zero
#print axioms QuantumGR.qeccIter_succ
#print axioms QuantumGR.qeccIter_nonneg
#print axioms QuantumGR.qeccIter_exact_doubly_exp
#print axioms QuantumGR.qeccIter_subthreshold_strict_decay
#print axioms QuantumGR.mesoError_nonneg
#print axioms QuantumGR.mesoError_pos
#print axioms QuantumGR.mesoError_ge_uv
#print axioms QuantumGR.mesoError_ge_ir
#print axioms QuantumGR.mesoError_am_gm_floor
#print axioms QuantumGR.mesoError_optimal_geometric_mean
#print axioms QuantumGR.mesoError_macroscopic_vanishes
#print axioms QuantumGR.mesoError_uv_quarters_on_doubling
#print axioms QuantumGR.mesoError_ir_quarters_on_halving
#print axioms QuantumGR.mesoError_plus_relative_entropy_floor

-- ============================================================================
-- 16. QuantumGR.LorentzProtectionAndNonlinearRegge (19 public theorems — Wave 8)
-- ============================================================================
#print axioms QuantumGR.cpsIRShift_pos
#print axioms QuantumGR.cps_fine_tuning_bound
#print axioms QuantumGR.cps_rules_out_unprotected_lattice
#print axioms QuantumGR.planck_protected_liv_vanishes
#print axioms QuantumGR.arrival_lag_exact
#print axioms QuantumGR.arrival_lag_pos_of_speed_gap
#print axioms QuantumGR.arrival_lag_zero_of_equal_speed
#print axioms QuantumGR.speed_gap_from_arrival_lag
#print axioms QuantumGR.conicalDeficit_pos
#print axioms QuantumGR.conicalDeficit_add
#print axioms QuantumGR.conical_closure_at_critical_mass
#print axioms QuantumGR.conicalCircRatio_pos_iff
#print axioms QuantumGR.conicalDeficit_lt_two_pi_iff
#print axioms QuantumGR.nonlinear_regge_excess_identity
#print axioms QuantumGR.nonlinear_regge_strictly_exceeds_linear
#print axioms QuantumGR.nonlinear_regge_rel_err_eq_sq
#print axioms QuantumGR.nonlinear_regge_unbounded_near_closure
#print axioms QuantumGR.nonlinear_regge_weak_field_one_percent
#print axioms QuantumGR.nonlinear_regge_strong_field_quarter_err

-- ============================================================================
-- 17. QuantumGR.PageWoottersAndComplexity (29 public theorems — Wave 9)
-- ============================================================================
#print axioms QuantumGR.redshiftRatio_pos
#print axioms QuantumGR.redshiftRatio_self
#print axioms QuantumGR.redshiftRatio_well_lt_one
#print axioms QuantumGR.redshiftRatio_high_gt_one
#print axioms QuantumGR.redshiftRatio_trans
#print axioms QuantumGR.redshiftRatio_symm_mul
#print axioms QuantumGR.redshiftRatio_frac_shift
#print axioms QuantumGR.redshiftRatio_flat_limit
#print axioms QuantumGR.redshiftRatio_mono_phi_B
#print axioms QuantumGR.clockEntPhase_pos
#print axioms QuantumGR.clockEntPhase_zero_newton
#print axioms QuantumGR.clockEntPhase_zero_time
#print axioms QuantumGR.clockEntPhase_symm
#print axioms QuantumGR.clockEntPhase_classical_vanishes
#print axioms QuantumGR.ofNat_le_ofNat
#print axioms QuantumGR.krylov_zero_dim
#print axioms QuantumGR.krylov_nonneg
#print axioms QuantumGR.krylov_le_max_index
#print axioms QuantumGR.krylov_basis_eq
#print axioms QuantumGR.krylov_basis_zero
#print axioms QuantumGR.krylov_basis_last
#print axioms QuantumGR.krylov_convex_combination
#print axioms QuantumGR.krylov_mono_dom
#print axioms QuantumGR.two_mul_finSum_val
#print axioms QuantumGR.krylov_uniform_eq_half_Dminus1
#print axioms QuantumGR.krylov_uniform_nonneg
#print axioms QuantumGR.krylov_uniform_strict_mono
#print axioms QuantumGR.krylovSatTime_pos
#print axioms QuantumGR.classical_wormhole_exceeds_quantum_ceiling

-- ============================================================================
-- 18. QuantumGR.AsymptoticSafetyAndWEP (30 public theorems — Wave 10)
-- ============================================================================
#print axioms QuantumGR.spectralDim_classical_ir
#print axioms QuantumGR.spectralDim_uv_fixed_point
#print axioms QuantumGR.spectralDim_pos
#print axioms QuantumGR.spectralDim_strict_mono
#print axioms QuantumGR.spectralDim_ge_two
#print axioms QuantumGR.spectralDim_le_four
#print axioms QuantumGR.spectralDim_in_two_to_four
#print axioms QuantumGR.betaG_gaussian_fixed_point
#print axioms QuantumGR.betaG_uv_fixed_point
#print axioms QuantumGR.betaG_zero_iff
#print axioms QuantumGR.betaG_pos_canonical
#print axioms QuantumGR.runningG_gaussian_ir_const
#print axioms QuantumGR.runningG_uv_antiscreening
#print axioms QuantumGR.runningG_uv_vanishes
#print axioms QuantumGR.lambdaDim_gaussian_const
#print axioms QuantumGR.spectralDim_diff_four
#print axioms QuantumGR.classical_wep_mass_independent
#print axioms QuantumGR.classical_wep_two_masses_equal
#print axioms QuantumGR.airyScaleCube_pos
#print axioms QuantumGR.airyScaleCube_zero_hbar
#print axioms QuantumGR.airyScaleCube_mass_ratio
#print axioms QuantumGR.airyScaleCube_strict_anti_mono_mass
#print axioms QuantumGR.airyScaleCube_strict_anti_mono_g
#print axioms QuantumGR.airyScaleCube_double_mass_quarters
#print axioms QuantumGR.airyEnergyCube_proportional_m
#print axioms QuantumGR.wepRatioCube_pos
#print axioms QuantumGR.wepRatioCube_vanishes_macro_mass
#print axioms QuantumGR.wepRatioCube_vanishes_macro_height
#print axioms QuantumGR.cowPhase_pos
#print axioms QuantumGR.cowPhase_mass_quadratic_violation

-- ============================================================================
-- 19. QuantumGR.SingularityResolutionAndSwampland (20 public theorems — Wave 11)
-- ============================================================================
#print axioms QuantumGR.haywardF_core_regular
#print axioms QuantumGR.haywardF_classical_limit
#print axioms QuantumGR.haywardF_zero_mass
#print axioms QuantumGR.haywardF_sub_schw_exact
#print axioms QuantumGR.haywardF_gt_schw
#print axioms QuantumGR.haywardF_le_one
#print axioms QuantumGR.haywardF_macro_vanishes
#print axioms QuantumGR.haywardCoreCap_pos
#print axioms QuantumGR.haywardCoreCap_anti_mono
#print axioms QuantumGR.haywardCoreCap_double_ell
#print axioms QuantumGR.quintEoS_slow_roll_lambda
#print axioms QuantumGR.quintEoS_kination
#print axioms QuantumGR.quintEoS_ge_neg_one
#print axioms QuantumGR.quintEoS_le_one
#print axioms QuantumGR.quintEoS_gt_neg_one_of_kinetic
#print axioms QuantumGR.quintEoS_accel_iff
#print axioms QuantumGR.quintEoS_shift_from_lambda
#print axioms QuantumGR.wgc_extremal_decay_superextremal
#print axioms QuantumGR.wgc_strict_decay_strictly_superextremal
#print axioms QuantumGR.wgc_charge_to_mass_ratio_ge_one

-- ============================================================================
-- 20. QuantumGR.ComputationalSpacetime (30 public theorems — Wave 12)
-- ============================================================================
#print axioms QuantumGR.permOp_inner_preserve
#print axioms QuantumGR.permOp_norm_preserve
#print axioms QuantumGR.permOp_comp
#print axioms QuantumGR.chsh_lhv_factor
#print axioms QuantumGR.chsh_lhv_upper_bound
#print axioms QuantumGR.chsh_lhv_lower_bound
#print axioms QuantumGR.chsh_lhv_sq_le_four
#print axioms QuantumGR.sdChsh_exceeds_classical
#print axioms QuantumGR.qcaStep_zero_outside
#print axioms QuantumGR.qcaIter_light_cone
#print axioms QuantumGR.qcaIter_point_light_cone
#print axioms QuantumGR.qcaStep_linear_zero
#print axioms QuantumGR.clockGravity_speed_bounds
#print axioms QuantumGR.clockGravity_dilation_gt_one
#print axioms QuantumGR.clockGravity_shapiro_excess_exact
#print axioms QuantumGR.clockGravity_shapiro_gt_newton
#print axioms QuantumGR.star_trans
#print axioms QuantumGR.diamond_strip
#print axioms QuantumGR.diamond_implies_confluent
#print axioms QuantumGR.normal_form_star_eq
#print axioms QuantumGR.confluent_unique_normal_form
#print axioms QuantumGR.confluent_implies_church_rosser
#print axioms QuantumGR.positive_multiway_no_cancellation
#print axioms QuantumGR.horizonBits_pos
#print axioms QuantumGR.horizonBits_double_horizon
#print axioms QuantumGR.compDE_pos
#print axioms QuantumGR.compDE_strict_anti_mono_horizon
#print axioms QuantumGR.compDE_mul_horizonBits_invariant
#print axioms QuantumGR.qca_quad_lt_linear_dispersion
#print axioms QuantumGR.hogan_gt_quadratic_strain

-- ============================================================================
-- 21. QuantumGR.SuperdeterministicSpacetime (30 public theorems — Wave 13)
-- ============================================================================
#print axioms QuantumGR.tvDist_nonneg
#print axioms QuantumGR.tvDist_symm
#print axioms QuantumGR.tvDist_self
#print axioms QuantumGR.abs_corr_sub_le_two_tvDist
#print axioms QuantumGR.bell_anchor_abs_le_two
#print axioms QuantumGR.hall_chsh_universal_upper_bound
#print axioms QuantumGR.hall_tsirelson_necessity
#print axioms QuantumGR.sdModel_weight_nonneg
#print axioms QuantumGR.sdModel_weight_sum_one
#print axioms QuantumGR.sdModel_marginal_A0_zero
#print axioms QuantumGR.sdModel_marginal_A1_zero
#print axioms QuantumGR.sdModel_marginal_B0_zero
#print axioms QuantumGR.sdModel_marginal_B1_zero
#print axioms QuantumGR.sdModel_chsh_exact
#print axioms QuantumGR.sdModel_pr_box_at_third
#print axioms QuantumGR.sdModel_tvDist_exact
#print axioms QuantumGR.sdModel_asymmetric_perturbation_signaling
#print axioms QuantumGR.detStep_add
#print axioms QuantumGR.detStep_bijective_left_inv
#print axioms QuantumGR.ontoState_sum_one
#print axioms QuantumGR.ontoState_exclusive
#print axioms QuantumGR.permOp_ontoState
#print axioms QuantumGR.sdVisibility_bounds
#print axioms QuantumGR.sdChaoticMixing_strict_decay
#print axioms QuantumGR.invariantSet_blocks_counterfactual
#print axioms QuantumGR.clockAccum_err_lt_one
#print axioms QuantumGR.clockAccum_scaled_err_bound
#print axioms QuantumGR.clockAccum_shapiro_pos
#print axioms QuantumGR.clockAccum_shapiro_monotone
#print axioms QuantumGR.bmv_sd_mimics_quantum_iff

-- ============================================================================
-- 22. QuantumGR.PreBinaryAndDynamicalSD (30 public theorems — Wave 14)
-- ============================================================================
#print axioms QuantumGR.tvDist_reindex
#print axioms QuantumGR.hvCorr_reindex
#print axioms QuantumGR.sdChshCorr_reindex
#print axioms QuantumGR.marginal_reindex
#print axioms QuantumGR.dary_bell_bound_invariant
#print axioms QuantumGR.dary_hall_bound_invariant
#print axioms QuantumGR.nonbinary_cannot_escape_bell
#print axioms QuantumGR.relabeling_preserves_zero_signaling
#print axioms QuantumGR.powF_nonneg
#print axioms QuantumGR.powF_le_one
#print axioms QuantumGR.powF_strict_anti_mono
#print axioms QuantumGR.powF_add
#print axioms QuantumGR.dynamical_tv_decay_iter
#print axioms QuantumGR.dynamical_chsh_decay_bound
#print axioms QuantumGR.chaos_bernoulli_chsh_ceiling
#print axioms QuantumGR.sd_survival_requires_noncontractive
#print axioms QuantumGR.dary_normalized_speed_invariant
#print axioms QuantumGR.dary_carry_rem_bound
#print axioms QuantumGR.dary_clockAccum_err_lt_one
#print axioms QuantumGR.dary_clockAccum_scaled_err_bound
#print axioms QuantumGR.dary_shapiro_delay_base_invariant
#print axioms QuantumGR.dary_shapiro_pos_and_monotone
#print axioms QuantumGR.dary_vs_binary_trajectory_gap
#print axioms QuantumGR.causalIso_refl
#print axioms QuantumGR.causalIso_symm
#print axioms QuantumGR.causalIso_trans
#print axioms QuantumGR.causalInterval_iso_iff
#print axioms QuantumGR.causalChain_iso_preserves
#print axioms QuantumGR.causal_irrefl_iso
#print axioms QuantumGR.causal_trans_iso
