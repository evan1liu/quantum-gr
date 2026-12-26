import QuantumGR.FieldAlgebra
import QuantumGR.DiscreteReggeGaussBonnet

/-!
# QuantumGR.BMVAndSuperfluidBridge

Machine-checked foundations for Wave 5 over any `OrderedField F` (zero `sorry`, zero custom axioms):
1. Complex arithmetic `CVal F` with Brahmagupta-Fibonacci multiplicativity `|a b|² = |a|² |b|²`.
2. BMV Tabletop Quantum Gravity Witness vs. Classical LOCC No-Entanglement Theorem:
   - Any factorizable / local-classical-phase state has identically zero Schmidt determinant
     and zero concurrence (`concurrenceSq = 0`).
   - A quantum-mediated gravitational phase `(cos φ, sin φ)` produces exact concurrence squared
     `concurrenceSq = (1 - cos φ) / 2`, strictly positive iff `cos φ < 1`, and maximal (`= 1`,
     exact Bell state) at `cos φ = -1` (`ΔΦ = π`).
3. Oppenheim (2023) Post-Quantum Classical Gravity Decoherence-Diffusion Trade-Off:
   `4 D₀ D₂ ≥ ħ² ⟹ D₂ ≥ ħ²/(4 D₀)`, `D₀ + D₂ ≥ ħ`, and strict experimental exclusion when
   `4 D₀_max D₂_max < ħ²`.
4. Berezhiani-Khoury Superfluid DM phase-transition monotonicity (dense low-velocity galaxies
   condense below `T_c` while hot diffuse clusters melt above `T_c`) and Maggiore traceless `RT`
   non-local dark-energy exact covariant conservation `Y' + 3(1 + w_RT) Y = 0` & phantom criterion.
-/

namespace QuantumGR

section Wave5Theorems

variable {F : Type u} [OrderedField F]

local instance : Std.Associative (α := F) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := F) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := F) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := F) (· * ·) := ⟨mul_comm⟩

-- ============================================================================
-- 1. Complex Pairs `CVal F` & Brahmagupta-Fibonacci Norm Identity
-- ============================================================================

/-- Complex number over an ordered field `F` represented by real & imaginary parts. -/
structure CVal (F : Type u) where
  re : F
  im : F

/-- Complex multiplication `(a + i b)(c + i d) = (ac - bd) + i(ad + bc)`. -/
def cMul (z w : CVal F) : CVal F :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Complex subtraction. -/
def cSub (z w : CVal F) : CVal F := ⟨z.re - w.re, z.im - w.im⟩

/-- Squared complex modulus `|z|² = re² + im²`. -/
def cNormSq (z : CVal F) : F := z.re * z.re + z.im * z.im

/-- Squared complex modulus is always nonnegative. -/
theorem cNormSq_nonneg (z : CVal F) : 0 ≤ cNormSq z :=
  add_nonneg (sq_nonneg z.re) (sq_nonneg z.im)

/-- `|z|² = 0` iff both real and imaginary parts vanish. -/
theorem cNormSq_eq_zero_iff (z : CVal F) : cNormSq z = 0 ↔ z.re = 0 ∧ z.im = 0 := by
  constructor
  · intro h
    have hre_le : z.re * z.re ≤ 0 := by
      have h1 := add_le_add_left (z.re * z.re) (sq_nonneg z.im)
      rw [add_zero] at h1; rw [← h]; exact h1
    have hre0 : z.re * z.re = 0 := le_antisymm hre_le (sq_nonneg z.re)
    have hre : z.re = 0 := by
      rcases mul_eq_zero.mp hre0 with hr | hr <;> exact hr
    have him0 : z.im * z.im = 0 := by
      unfold cNormSq at h; rw [hre, mul_zero, zero_add] at h; exact h
    have him : z.im = 0 := by
      rcases mul_eq_zero.mp him0 with hi | hi <;> exact hi
    exact ⟨hre, him⟩
  · rintro ⟨hr, hi⟩
    unfold cNormSq; rw [hr, hi, mul_zero, add_zero]

/-- Complex multiplication is commutative. -/
theorem cMul_comm (z w : CVal F) : cMul z w = cMul w z := by
  unfold cMul; congr 1
  · rw [mul_comm z.re w.re, mul_comm z.im w.im]
  · rw [mul_comm z.re w.im, mul_comm z.im w.re, add_comm]

/-- Complex multiplication is associative. -/
theorem cMul_assoc (a b c : CVal F) : cMul (cMul a b) c = cMul a (cMul b c) := by
  unfold cMul; dsimp; congr 1
  · rw [sub_mul, right_distrib, mul_sub, left_distrib,
        sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        neg_add, neg_add]
    ac_rfl
  · rw [sub_mul, right_distrib, left_distrib, mul_sub,
        sub_eq_add_neg, sub_eq_add_neg]
    ac_rfl

/-- **Brahmagupta-Fibonacci Identity:** `|z · w|² = |z|² · |w|²`. -/
theorem cNormSq_mul (z w : CVal F) : cNormSq (cMul z w) = cNormSq z * cNormSq w := by
  unfold cNormSq cMul
  have hcross :
      (z.re * w.re) * (z.im * w.im) + -((z.re * w.re) * (z.im * w.im)) = 0 :=
    add_right_neg _
  rw [sub_mul, mul_sub, mul_sub, right_distrib, left_distrib, left_distrib,
      right_distrib, left_distrib, left_distrib,
      sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
  have h1 : (z.re * w.re) * (z.im * w.im) = (z.re * w.im) * (z.im * w.re) := by ac_rfl
  have h2 : (z.im * w.im) * (z.re * w.re) = (z.im * w.re) * (z.re * w.im) := by ac_rfl
  calc
    (z.re * w.re * (z.re * w.re) + -(z.re * w.re * (z.im * w.im))) +
        (-(z.im * w.im * (z.re * w.re)) + z.im * w.im * (z.im * w.im)) +
      (z.re * w.im * (z.re * w.im) + z.re * w.im * (z.im * w.re) +
        (z.im * w.re * (z.re * w.im) + z.im * w.re * (z.im * w.re)))
      = (z.re * z.re * (w.re * w.re) + z.re * z.re * (w.im * w.im) +
          (z.im * z.im * (w.re * w.re) + z.im * z.im * (w.im * w.im))) +
        ((z.re * w.im * (z.im * w.re) + -(z.re * w.re * (z.im * w.im))) +
          (z.im * w.re * (z.re * w.im) + -(z.im * w.im * (z.re * w.re)))) := by ac_rfl
    _ = (z.re * z.re * (w.re * w.re) + z.re * z.re * (w.im * w.im) +
          (z.im * z.im * (w.re * w.re) + z.im * z.im * (w.im * w.im))) + (0 + 0) := by
            rw [← h1, ← h2, add_right_neg, add_right_neg]
    _ = z.re * z.re * (w.re * w.re) + z.re * z.re * (w.im * w.im) +
          (z.im * z.im * (w.re * w.re) + z.im * z.im * (w.im * w.im)) := by
            rw [add_zero, add_zero]

-- ============================================================================
-- 2. BMV Quantum Gravity Witness vs. Classical LOCC No-Entanglement Theorem
-- ============================================================================

/-- 2-qubit pure-state Schmidt determinant `c00·c11 - c01·c10`. -/
def schmidtDet (c00 c01 c10 c11 : CVal F) : CVal F :=
  cSub (cMul c00 c11) (cMul c01 c10)

/-- Squared Wootters concurrence `C² = 4 |c00 c11 - c01 c10|²`. -/
def concurrenceSq (c00 c01 c10 c11 : CVal F) : F :=
  (4 : F) * cNormSq (schmidtDet c00 c01 c10 c11)

/-- `C² ≥ 0` always. -/
theorem concurrenceSq_nonneg (c00 c01 c10 c11 : CVal F) :
    0 ≤ concurrenceSq c00 c01 c10 c11 :=
  mul_nonneg (le_of_lt (ofNat_pos (by decide))) (cNormSq_nonneg _)

/-- **Classical LOCC Zero-Entanglement Theorem:**
    Every separable product state `(a0 b0, a0 b1, a1 b0, a1 b1)` has identically zero Schmidt
    determinant and zero concurrence (`C² = 0`). -/
theorem locc_product_state_zero_concurrence (a0 a1 b0 b1 : CVal F) :
    schmidtDet (cMul a0 b0) (cMul a0 b1) (cMul a1 b0) (cMul a1 b1) = ⟨0, 0⟩ ∧
    concurrenceSq (cMul a0 b0) (cMul a0 b1) (cMul a1 b0) (cMul a1 b1) = 0 := by
  have heq : cMul (cMul a0 b0) (cMul a1 b1) = cMul (cMul a0 b1) (cMul a1 b0) := by
    calc cMul (cMul a0 b0) (cMul a1 b1)
        = cMul a0 (cMul b0 (cMul a1 b1)) := cMul_assoc a0 b0 (cMul a1 b1)
      _ = cMul a0 (cMul (cMul b0 a1) b1) := by rw [cMul_assoc b0 a1 b1]
      _ = cMul a0 (cMul b1 (cMul b0 a1)) := by rw [cMul_comm (cMul b0 a1) b1]
      _ = cMul a0 (cMul b1 (cMul a1 b0)) := by rw [cMul_comm b0 a1]
      _ = cMul (cMul a0 b1) (cMul a1 b0) := (cMul_assoc a0 b1 (cMul a1 b0)).symm
  have hdet : schmidtDet (cMul a0 b0) (cMul a0 b1) (cMul a1 b0) (cMul a1 b1) = ⟨0, 0⟩ := by
    unfold schmidtDet; rw [heq]; unfold cSub; simp [sub_self]
  refine ⟨hdet, ?_⟩
  unfold concurrenceSq; rw [hdet]; unfold cNormSq; rw [mul_zero, add_zero, mul_zero]

/-- **BMV Quantum-Mediator Concurrence Formula:**
    For the BMV interferometer state `(1/2, 1/2, (cos φ + i sin φ)/2, 1/2)` with
    `cos²φ + sin²φ = 1`, squared concurrence equals `(1 - cos φ) / 2` (`= sin²(ΔΦ/2)`). -/
theorem bmv_quantum_phase_concurrence_formula {c s : F} (hunit : c * c + s * s = 1) :
    let h : CVal F := ⟨(1 : F) / (2 : F), 0⟩
    let ph : CVal F := ⟨c / (2 : F), s / (2 : F)⟩
    concurrenceSq h h ph h = (1 - c) / (2 : F) := by
  intro h ph
  have h4 : (4 : F) = (2 : F) * (2 : F) := ofNat_mul 2 2
  have hdet_re : (schmidtDet h h ph h).re = (1 - c) / (4 : F) := by
    unfold schmidtDet cSub cMul; dsimp [h, ph]
    rw [mul_zero, zero_mul, sub_zero, sub_zero, div_eq_mul_inv, div_eq_mul_inv,
        div_eq_mul_inv, one_mul]
    calc Field.inv (2 : F) * Field.inv (2 : F) - Field.inv (2 : F) * (c * Field.inv (2 : F))
        = (1 : F) * (Field.inv (2 : F) * Field.inv (2 : F)) -
          c * (Field.inv (2 : F) * Field.inv (2 : F)) := by rw [one_mul]; congr 1; ac_rfl
      _ = (1 - c) * (Field.inv (2 : F) * Field.inv (2 : F)) := (sub_mul 1 c _).symm
      _ = (1 - c) * Field.inv (4 : F) := by rw [← inv_mul, ← h4]
  have hdet_im : (schmidtDet h h ph h).im = (-s) / (4 : F) := by
    unfold schmidtDet cSub cMul; dsimp [h, ph]
    rw [mul_zero, zero_mul, add_zero, zero_mul, add_zero, zero_sub,
        div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, one_mul]
    calc -(Field.inv (2 : F) * (s * Field.inv (2 : F)))
        = -(s * (Field.inv (2 : F) * Field.inv (2 : F))) := by congr 1; ac_rfl
      _ = -(s * Field.inv (4 : F)) := by rw [← inv_mul, ← h4]
      _ = (-s) * Field.inv (4 : F) := (neg_mul s _).symm
  unfold concurrenceSq cNormSq
  rw [hdet_re, hdet_im]
  have hnum : (1 - c) * (1 - c) + (-s) * (-s) = (2 : F) * (1 - c) := by
    rw [neg_mul_neg, sub_mul, mul_sub, mul_sub, one_mul, mul_one,
        sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    calc (1 + -(1 * c)) + (-c + c * c) + s * s
        = (1 + (c * c + s * s)) + (-c + -c) := by rw [one_mul]; ac_rfl
      _ = (1 + 1) + (-c + -c) := by rw [hunit]
      _ = (2 : F) * (1 - c) := by
            rw [two_eq_one_add_one, right_distrib, one_mul, sub_eq_add_neg]; ac_rfl
  have h4ne : (4 : F) ≠ 0 := ofNat_ne_zero (by decide)
  rw [div_eq_mul_inv (1 - c) (4 : F), div_eq_mul_inv (-s) (4 : F),
      show ((1 - c) * Field.inv (4 : F)) * ((1 - c) * Field.inv (4 : F)) +
           ((-s) * Field.inv (4 : F)) * ((-s) * Field.inv (4 : F)) =
           ((1 - c) * (1 - c) + (-s) * (-s)) * (Field.inv (4 : F) * Field.inv (4 : F)) by
        rw [right_distrib]; congr 1 <;> ac_rfl,
      hnum]
  calc (4 : F) * ((2 : F) * (1 - c) * (Field.inv (4 : F) * Field.inv (4 : F)))
      = ((4 : F) * Field.inv (4 : F)) * ((2 : F) * (1 - c) * Field.inv (4 : F)) := by ac_rfl
    _ = (1 : F) * ((2 : F) * (1 - c) * Field.inv ((2 : F) * (2 : F))) := by
          rw [mul_inv_cancel h4ne, ← h4]
    _ = ((2 : F) * Field.inv (2 : F)) * ((1 - c) * Field.inv (2 : F)) := by
          rw [one_mul, inv_mul]; ac_rfl
    _ = (1 - c) / (2 : F) := by rw [mul_inv_cancel two_ne_zero, one_mul, div_eq_mul_inv]

/-- **BMV Non-Zero Entanglement Witness Criterion:**
    Quantum gravitational entanglement is strictly positive iff `cos φ < 1`. -/
theorem bmv_nonzero_entanglement_iff {c s : F} (hunit : c * c + s * s = 1) :
    let h : CVal F := ⟨(1 : F) / (2 : F), 0⟩
    let ph : CVal F := ⟨c / (2 : F), s / (2 : F)⟩
    0 < concurrenceSq h h ph h ↔ c < 1 := by
  intro h ph
  rw [bmv_quantum_phase_concurrence_formula hunit]
  constructor
  · intro hpos
    have hmul := mul_lt_mul_of_pos_right hpos zero_lt_two
    rw [zero_mul, div_mul_cancel (1 - c) two_ne_zero] at hmul
    exact sub_pos.mp hmul
  · intro hlt
    exact div_pos (sub_pos.mpr hlt) zero_lt_two

/-- **BMV Local Classical Phase Separability Corollary:**
    Applying arbitrary local classical gravitational phase factors `(u0, u1)` on mass 1 and
    `(v0, v1)` on mass 2 to `(1/2, 1/2, 1/2, 1/2)` always preserves `concurrenceSq = 0`. -/
theorem locc_local_phase_preserves_separability (u0 u1 v0 v1 : CVal F) :
    let h : CVal F := ⟨(1 : F) / (2 : F), 0⟩
    concurrenceSq (cMul (cMul h u0) v0) (cMul (cMul h u0) v1)
                  (cMul (cMul h u1) v0) (cMul (cMul h u1) v1) = 0 := by
  intro h
  exact (locc_product_state_zero_concurrence (cMul h u0) (cMul h u1) v0 v1).2

/-- **BMV Unitarity Ceiling (`C² ≤ 1`):**
    Any unit-circle gravitational phase `cos²φ + sin²φ = 1` satisfies `C² = (1 - cos φ)/2 ≤ 1`. -/
theorem bmv_concurrence_le_one {c s : F} (hunit : c * c + s * s = 1) :
    let h : CVal F := ⟨(1 : F) / (2 : F), 0⟩
    let ph : CVal F := ⟨c / (2 : F), s / (2 : F)⟩
    concurrenceSq h h ph h ≤ 1 := by
  intro h ph
  rw [bmv_quantum_phase_concurrence_formula hunit, div_le_iff zero_lt_two, one_mul]
  have hc2 : c * c ≤ 1 := by
    have h1 := add_le_add_left (c * c) (sq_nonneg s)
    rw [add_zero, hunit] at h1; exact h1
  have hge : (-1 : F) ≤ c := by
    apply le_of_not_gt; intro hlt
    have hneg : 1 < -c := by
      have h1 := neg_lt_neg hlt; rwa [neg_neg] at h1
    have h1lt : 1 < (-c) * (-c) := by
      have hpos : 0 < -c := lt_trans zero_lt_one hneg
      have hm1 := mul_lt_mul_of_pos_right hneg hpos
      rw [one_mul] at hm1
      exact lt_trans hneg hm1
    rw [neg_mul_neg] at h1lt
    exact not_lt_of_ge hc2 h1lt
  have h1c : 1 - c ≤ (2 : F) := by
    rw [two_eq_one_add_one, sub_eq_add_neg]
    have hnc : -c ≤ 1 := by
      have h1 := neg_le_neg hge; rwa [neg_neg] at h1
    exact add_le_add_left 1 hnc
  exact h1c

/-- **BMV Maximal Bell State at `ΔΦ = π` (`cos φ = -1, sin φ = 0`):** `C² = 1`. -/
theorem bmv_maximal_bell_at_pi :
    let h : CVal F := ⟨(1 : F) / (2 : F), 0⟩
    let ph : CVal F := ⟨(-1 : F) / (2 : F), 0 / (2 : F)⟩
    concurrenceSq h h ph h = 1 := by
  intro h ph
  have hunit : (-1 : F) * (-1 : F) + (0 : F) * (0 : F) = 1 := by
    rw [neg_mul_neg, one_mul, mul_zero, add_zero]
  rw [bmv_quantum_phase_concurrence_formula hunit, sub_eq_add_neg, neg_neg,
      ← two_eq_one_add_one, div_self two_ne_zero]

-- ============================================================================
-- 3. Oppenheim (2023) Post-Quantum Classical Gravity Trade-Off Bounds
-- ============================================================================

/-- **Oppenheim Reciprocal Floor:** `4 D₀ D₂ ≥ ħ²` with `D₀ > 0` forces `D₂ ≥ ħ² / (4 D₀)`. -/
theorem oppenheim_reciprocal_bound {D0 D2 hbar : F}
    (hD0 : 0 < D0) (htrade : hbar * hbar ≤ (4 : F) * D0 * D2) :
    (hbar * hbar) / ((4 : F) * D0) ≤ D2 := by
  have h4D0 : 0 < (4 : F) * D0 := mul_pos (ofNat_pos (by decide)) hD0
  rw [div_le_iff h4D0]
  calc hbar * hbar ≤ (4 : F) * D0 * D2 := htrade
    _ = D2 * ((4 : F) * D0) := by ac_rfl

/-- **Oppenheim AM-GM Total Noise Floor:** `4 D₀ D₂ ≥ ħ²` implies `(D₀ + D₂)² ≥ ħ²`. -/
theorem oppenheim_sum_sq_bound {D0 D2 hbar : F}
    (htrade : hbar * hbar ≤ (4 : F) * D0 * D2) :
    hbar * hbar ≤ (D0 + D2) * (D0 + D2) := by
  have hdiff : 0 ≤ (D0 - D2) * (D0 - D2) := sq_nonneg (D0 - D2)
  have hid : (D0 + D2) * (D0 + D2) = (4 : F) * D0 * D2 + (D0 - D2) * (D0 - D2) := by
    have h4 : (4 : F) = (2 : F) * (2 : F) := ofNat_mul 2 2
    have h4exp : (4 : F) * D0 * D2 = (D0 * D2 + D0 * D2) + (D0 * D2 + D0 * D2) := by
      rw [h4, two_eq_one_add_one, right_distrib, one_mul, right_distrib, right_distrib,
          right_distrib, one_mul, right_distrib]
    have hlhs : (D0 + D2) * (D0 + D2) = D0 * D0 + D2 * D2 + (D0 * D2 + D0 * D2) := by
      rw [right_distrib, left_distrib, left_distrib, mul_comm D2 D0]; ac_rfl
    have hrhs : (D0 - D2) * (D0 - D2) = D0 * D0 + D2 * D2 + (-(D0 * D2) + -(D0 * D2)) := by
      rw [sub_mul, mul_sub, mul_sub, mul_comm D2 D0,
          sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
    rw [hlhs, h4exp, hrhs]
    calc D0 * D0 + D2 * D2 + (D0 * D2 + D0 * D2)
        = (D0 * D0 + D2 * D2 + (D0 * D2 + D0 * D2)) +
          ((D0 * D2 + -(D0 * D2)) + (D0 * D2 + -(D0 * D2))) := by
            rw [add_right_neg, add_zero, add_zero]
      _ = (D0 * D2 + D0 * D2 + (D0 * D2 + D0 * D2)) +
          (D0 * D0 + D2 * D2 + (-(D0 * D2) + -(D0 * D2))) := by ac_rfl
  have hge : (4 : F) * D0 * D2 ≤ (D0 + D2) * (D0 + D2) := by
    rw [hid]
    have h := add_le_add_left ((4 : F) * D0 * D2) hdiff
    rwa [add_zero] at h
  exact le_trans htrade hge

/-- **Oppenheim Linear Total-Noise Floor (`ħ ≤ D₀ + D₂`):**
    You cannot make both gravitational decoherence and metric diffusion simultaneously tiny. -/
theorem oppenheim_linear_sum_bound {D0 D2 hbar : F}
    (hD0 : 0 ≤ D0) (hD2 : 0 ≤ D2)
    (htrade : hbar * hbar ≤ (4 : F) * D0 * D2) :
    hbar ≤ D0 + D2 := by
  have hsq := oppenheim_sum_sq_bound htrade
  apply le_of_not_gt; intro hlt
  have hs0 : 0 ≤ D0 + D2 := add_nonneg hD0 hD2
  have h1 : (D0 + D2) * (D0 + D2) ≤ (D0 + D2) * hbar :=
    mul_le_mul_of_nonneg_left (le_of_lt hlt) hs0
  have h2 : (D0 + D2) * hbar < hbar * hbar :=
    mul_lt_mul_of_pos_right hlt (lt_of_le_of_lt hs0 hlt)
  exact not_lt_of_ge hsq (lt_of_le_of_lt h1 h2)

/-- **Oppenheim Experimental Squeezing Theorem:**
    If precision force + interferometry bounds satisfy `D₀ ≤ D0_max`, `D₂ ≤ D2_max`, and
    `4 D0_max D2_max < ħ²`, then no classical-gravity model obeying `4 D₀ D₂ ≥ ħ²` can survive. -/
theorem oppenheim_experimental_exclusion {D0 D2 D0_max D2_max hbar : F}
    (hD0 : 0 ≤ D0) (hD2 : 0 ≤ D2) (h1 : D0 ≤ D0_max) (h2 : D2 ≤ D2_max)
    (hsq : (4 : F) * D0_max * D2_max < hbar * hbar)
    (htrade : hbar * hbar ≤ (4 : F) * D0 * D2) : False := by
  have hD0m : 0 ≤ D0_max := le_trans hD0 h1
  have hprod : D0 * D2 ≤ D0_max * D2_max :=
    le_trans (mul_le_mul_of_nonneg_right h1 hD2) (mul_le_mul_of_nonneg_left h2 hD0m)
  have h4prod : (4 : F) * (D0 * D2) ≤ (4 : F) * (D0_max * D2_max) :=
    mul_le_mul_of_nonneg_left hprod (le_of_lt (ofNat_pos (by decide)))
  rw [← mul_assoc, ← mul_assoc] at h4prod
  exact not_lt_of_ge (le_trans htrade h4prod) hsq

-- ============================================================================
-- 4. Superfluid DM Phase Transition & Traceless RT Conservation
-- ============================================================================

/-- **Superfluid DM Virial-to-Critical Ratio Monotonicity:**
    Writing `T_vir / T_c = C · v² / ρ_p` (`C > 0`, `ρ_p = ρ^(2/3) > 0`), a cooler/denser galactic
    halo (`v1 ≤ v2`, `ρ_p2 ≤ ρ_p1`) always has strictly smaller or equal `T_vir / T_c` than a
    hotter/more-diffuse cluster halo — explaining why galaxies condense while clusters melt. -/
theorem superfluid_galaxy_vs_cluster_monotone {C v1 v2 r1 r2 : F}
    (hC : 0 < C) (hv1 : 0 ≤ v1) (hv12 : v1 ≤ v2) (hr2 : 0 < r2) (hr21 : r2 ≤ r1) :
    (C * (v1 * v1)) / r1 ≤ (C * (v2 * v2)) / r2 := by
  have hv2 : 0 ≤ v2 := le_trans hv1 hv12
  have hr1 : 0 < r1 := lt_of_lt_of_le hr2 hr21
  have hvsq : v1 * v1 ≤ v2 * v2 :=
    le_trans (mul_le_mul_of_nonneg_right hv12 hv1) (mul_le_mul_of_nonneg_left hv12 hv2)
  have hnum : C * (v1 * v1) ≤ C * (v2 * v2) :=
    mul_le_mul_of_nonneg_left hvsq (le_of_lt hC)
  have hstep1 : (C * (v1 * v1)) / r1 ≤ (C * (v2 * v2)) / r1 :=
    div_le_div_of_nonneg_right hnum (le_of_lt (inv_pos hr1) |> fun _ => le_of_lt hr1)
  have hinv : Field.inv r1 ≤ Field.inv r2 := by
    have hmul := mul_le_mul_of_nonneg_right hr21 (le_of_lt (inv_pos (mul_pos hr1 hr2)))
    rw [show r2 * Field.inv (r1 * r2) = Field.inv r1 by
      rw [inv_mul, mul_comm (Field.inv r1), ← mul_assoc, mul_inv_cancel (ne_of_gt hr2), one_mul],
        show r1 * Field.inv (r1 * r2) = Field.inv r2 by
      rw [inv_mul, ← mul_assoc, mul_inv_cancel (ne_of_gt hr1), one_mul]] at hmul
    exact hmul
  have hstep2 : (C * (v2 * v2)) / r1 ≤ (C * (v2 * v2)) / r2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv (mul_nonneg (le_of_lt hC) (sq_nonneg v2))
  exact le_trans hstep1 hstep2

/-- **Maggiore Traceless `RT` Exact Covariant Conservation Identity:**
    With `dY = -3 (Y - U + 2 W)` and `w_RT = -1 + (Y - U + 2 W) / Y` (`Y ≠ 0`),
    exact dark-energy conservation `dY + 3 (1 + w_RT) Y = 0` holds identically. -/
theorem traceless_rt_exact_conservation {Y U W : F} (hY : Y ≠ 0) :
    let dY := -(3 : F) * (Y - U + (2 : F) * W)
    let w_RT := (-1 : F) + (Y - U + (2 : F) * W) / Y
    dY + (3 : F) * (1 + w_RT) * Y = 0 := by
  intro dY w_RT
  have h1w : 1 + w_RT = (Y - U + (2 : F) * W) / Y := by
    dsimp [w_RT]; rw [← add_assoc, add_right_neg, zero_add]
  rw [h1w]
  dsimp [dY]
  rw [mul_assoc, div_mul_cancel _ hY, neg_mul, add_left_neg]

/-- **Maggiore Traceless `RT` Phantom Criterion:**
    For positive effective dark energy `Y > 0`, `w_RT < -1` iff `Y - U + 2 W < 0`. -/
theorem traceless_rt_phantom_iff {Y U W : F} (hY : 0 < Y) :
    (-1 : F) + (Y - U + (2 : F) * W) / Y < (-1 : F) ↔ Y - U + (2 : F) * W < 0 := by
  constructor
  · intro h
    have hq : (Y - U + (2 : F) * W) / Y < 0 := by
      have h1 := add_lt_add_left (1 : F) h
      rw [← add_assoc, add_right_neg, zero_add] at h1
      exact h1
    have hmul := mul_lt_mul_of_pos_right hq hY
    rw [zero_mul, div_mul_cancel _ (ne_of_gt hY)] at hmul
    exact hmul
  · intro h
    have hq : (Y - U + (2 : F) * W) / Y < 0 := by
      have hmul := mul_lt_mul_of_pos_right h (inv_pos hY)
      rw [zero_mul, ← div_eq_mul_inv] at hmul
      exact hmul
    have h1 := add_lt_add_left (-1 : F) hq
    rwa [add_zero] at h1

/-- **Maggiore Traceless `RT` Strict Dark Energy Excess (`Λ = 0`):**
    With `h² = Ω_bg + γ Y` (`γ > 0`, `Y > 0`), effective dark energy strictly boosts `h² > Ω_bg`. -/
theorem traceless_rt_positive_excess {om_bg γ Y : F} (hγ : 0 < γ) (hY : 0 < Y) :
    om_bg < om_bg + γ * Y := by
  have h := add_lt_add_left om_bg (mul_pos hγ hY)
  rwa [add_zero] at h

end Wave5Theorems

end QuantumGR
