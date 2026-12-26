import QuantumGR.FieldAlgebra
import QuantumGR.Ehrenfest
import QuantumGR.EntropyFirstLaw
import QuantumGR.WeinbergWitten
import QuantumGR.JacobsonAndBianchi
import QuantumGR.DiscreteReggeGaussBonnet
import QuantumGR.LocalUnitaryBlindness
import QuantumGR.DecoherencePointerBounds

/-!
# QuantumGR.Audit

Exhaustive axiom audit across EVERY single public theorem in the `QuantumGR`
formal verification suite (257 theorems total: 220 Wave 1 + 37 Wave 2). Run via:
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
