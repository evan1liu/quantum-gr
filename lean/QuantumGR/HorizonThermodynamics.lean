import QuantumGR.FieldAlgebra
import QuantumGR.DiscreteReggeGaussBonnet

/-!
# QuantumGR.HorizonThermodynamics

Schwarzschild black hole horizon thermodynamics over any `OrderedField F` (`0 < pi`, `0 < G`):
area law, Bekenstein-Hawking entropy, Hawking temperature, Smarr relation, First & Second Laws,
Hawking merger area theorem + radiation cap (< 30% equal-mass ceiling), and macroscopic GR limits.
-/

namespace QuantumGR

section HorizonDefinitions

variable {F : Type u} [OrderedField F]

local instance : Std.Associative (α := F) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := F) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := F) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := F) (· * ·) := ⟨mul_comm⟩

/-- Schwarzschild radius `r_s = 2 G M`. -/
def r_s (G M : F) : F := (2 : F) * G * M
/-- Event horizon area `A_BH = 16 π G² M²`. -/
def A_BH (pi G M : F) : F := (16 : F) * pi * G * G * M * M
/-- Bekenstein-Hawking entropy `S_BH = 4 π G M²`. -/
def S_BH (pi G M : F) : F := (4 : F) * pi * G * M * M
/-- Surface gravity `κ = 1 / (4 G M)`. -/
def kappa_BH (G M : F) : F := (1 : F) / ((4 : F) * G * M)
/-- Hawking temperature `T_H = 1 / (8 π G M)`. -/
def T_H (pi G M : F) : F := (1 : F) / ((8 : F) * pi * G * M)
/-- Stefan-Boltzmann Hawking luminosity `L_H = c_SB / M²`. -/
def L_H (c_SB _pi _G M : F) : F := c_SB / (M * M)

private theorem sq_add_eq (x y : F) : (x + y) * (x + y) = x * x + (2 : F) * x * y + y * y := by
  have h2 : x * y + x * y = (2 : F) * x * y := by
    rw [two_eq_one_add_one, right_distrib, one_mul, right_distrib]
  rw [right_distrib, left_distrib, left_distrib, mul_comm y x, ← h2]; ac_rfl

private theorem lt_add_of_pos_right {a b : F} (hb : 0 < b) : a < a + b := by
  have h := add_lt_add_left a hb; rw [add_zero] at h; exact h

private theorem lt_add_of_pos_left {a b : F} (ha : 0 < a) : b < a + b := by
  rw [add_comm]; exact lt_add_of_pos_right ha

/-- Strict inversion reverses order on positive elements: `0 < a < b ⟹ 1/b < 1/a`. -/
theorem one_div_lt_one_div_of_pos {a b : F} (ha : 0 < a) (hab : a < b) :
    (1 : F) / b < (1 : F) / a := by
  have hb : 0 < b := lt_trans ha hab
  have h1 := mul_lt_mul_of_pos_right hab (inv_pos (mul_pos ha hb))
  rw [show a * Field.inv (a * b) = (1 : F) / b by rw [inv_mul, ← mul_assoc, mul_inv_cancel (ne_of_gt ha), one_mul, one_div],
      show b * Field.inv (a * b) = (1 : F) / a by rw [inv_mul, mul_comm (Field.inv a), ← mul_assoc, mul_inv_cancel (ne_of_gt hb), one_mul, one_div]] at h1
  exact h1

/-- Horizon area equals `4 π r_s²`. -/
theorem A_BH_eq_four_pi_rs_sq (pi G M : F) :
    A_BH pi G M = (4 : F) * pi * (r_s G M * r_s G M) := by
  unfold A_BH r_s
  rw [show (16 : F) = (4 : F) * 4 from ofNat_mul 4 4, show (4 : F) = (2 : F) * 2 from ofNat_mul 2 2]; ac_rfl

/-- Bekenstein-Hawking area law: `S_BH = A_BH / (4 G)`. -/
theorem S_BH_eq_area_div_four_G (pi G M : F) (hG : G ≠ 0) :
    S_BH pi G M = A_BH pi G M / ((4 : F) * G) := by
  have h4G : (4 : F) * G ≠ 0 := mul_ne_zero (ofNat_ne_zero (n := 4) (by decide)) hG
  have hnum : A_BH pi G M = S_BH pi G M * ((4 : F) * G) := by
    unfold A_BH S_BH; rw [show (16 : F) = (4 : F) * 4 from ofNat_mul 4 4]; ac_rfl
  rw [hnum, mul_div_cancel _ h4G]

/-- Hawking temperature equals surface gravity over `2π`: `T_H = κ / (2π)`. -/
theorem T_H_eq_kappa_div_two_pi (pi G M : F) :
    T_H pi G M = kappa_BH G M / ((2 : F) * pi) := by
  unfold T_H kappa_BH; rw [div_div]; congr 1
  rw [show (8 : F) = (4 : F) * 2 from ofNat_mul 4 2]; ac_rfl

theorem r_s_pos {G M : F} (hG : 0 < G) (hM : 0 < M) : 0 < r_s G M :=
  mul_pos (mul_pos zero_lt_two hG) hM
theorem A_BH_pos {pi G M : F} (hpi : 0 < pi) (hG : 0 < G) (hM : 0 < M) : 0 < A_BH pi G M :=
  mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (ofNat_pos (n := 16) (by decide)) hpi) hG) hG) hM) hM
theorem S_BH_pos {pi G M : F} (hpi : 0 < pi) (hG : 0 < G) (hM : 0 < M) : 0 < S_BH pi G M :=
  mul_pos (mul_pos (mul_pos (mul_pos (ofNat_pos (n := 4) (by decide)) hpi) hG) hM) hM
theorem kappa_BH_pos {G M : F} (hG : 0 < G) (hM : 0 < M) : 0 < kappa_BH G M :=
  div_pos zero_lt_one (mul_pos (mul_pos (ofNat_pos (n := 4) (by decide)) hG) hM)
theorem T_H_pos {pi G M : F} (hpi : 0 < pi) (hG : 0 < G) (hM : 0 < M) : 0 < T_H pi G M :=
  div_pos zero_lt_one (mul_pos (mul_pos (mul_pos (ofNat_pos (n := 8) (by decide)) hpi) hG) hM)
theorem L_H_pos {c_SB pi G M : F} (hc : 0 < c_SB) (hM : 0 < M) : 0 < L_H c_SB pi G M :=
  div_pos hc (mul_pos hM hM)

/-- Negative heat capacity: heavier Schwarzschild black holes are strictly colder. -/
theorem T_H_antitone {pi G M1 M2 : F} (hpi : 0 < pi) (hG : 0 < G)
    (hM1 : 0 < M1) (hM12 : M1 < M2) : T_H pi G M2 < T_H pi G M1 := by
  unfold T_H
  have hc : 0 < (8 : F) * pi * G := mul_pos (mul_pos (ofNat_pos (n := 8) (by decide)) hpi) hG
  exact one_div_lt_one_div_of_pos (mul_pos hc hM1) (mul_lt_mul_of_pos_left hM12 hc)

/-- Exact First Law (`T_H · 8π G M = 1`), finite entropy increment, and strict quadratic
    Second-Law positivity `dM / T_H < S_BH(M + dM) - S_BH(M)` for `dM > 0`. -/
theorem first_law_bh_exact_differential (pi G M dM : F)
    (hpi : 0 < pi) (hG : 0 < G) (hM : 0 < M) :
    T_H pi G M * ((8 : F) * pi * G * M) = 1 ∧
    S_BH pi G (M + dM) - S_BH pi G M =
      ((8 : F) * pi * G * M) * dM + (4 : F) * pi * G * dM * dM ∧
    (0 < dM → dM / T_H pi G M < S_BH pi G (M + dM) - S_BH pi G M) := by
  have hden : 0 < (8 : F) * pi * G * M :=
    mul_pos (mul_pos (mul_pos (ofNat_pos (n := 8) (by decide)) hpi) hG) hM
  have hinc : S_BH pi G (M + dM) - S_BH pi G M =
      ((8 : F) * pi * G * M) * dM + (4 : F) * pi * G * dM * dM := by
    unfold S_BH
    rw [show (4 : F) * pi * G * (M + dM) * (M + dM) =
        (((8 : F) * pi * G * M) * dM + (4 : F) * pi * G * dM * dM) + (4 : F) * pi * G * M * M by
      rw [mul_assoc ((4 : F) * pi * G), sq_add_eq, left_distrib, left_distrib,
          show (8 : F) = (4 : F) * 2 from ofNat_mul 4 2]; ac_rfl,
      add_sub_cancel]
  refine ⟨div_mul_cancel 1 (ne_of_gt hden), hinc, fun hdM => ?_⟩
  rw [show dM / T_H pi G M = ((8 : F) * pi * G * M) * dM by
        unfold T_H; rw [div_eq_mul_inv, inv_div, div_one, mul_comm], hinc]
  exact lt_add_of_pos_right (mul_pos (mul_pos (mul_pos (mul_pos (ofNat_pos (n := 4) (by decide)) hpi) hG) hdM) hdM)

/-- Smarr relation for a Schwarzschild black hole: `2 T_H S_BH = M`. -/
theorem smarr_relation_schwarzschild (pi G M : F)
    (hpi : 0 < pi) (hG : 0 < G) (hM : 0 < M) :
    (2 : F) * T_H pi G M * S_BH pi G M = M := by
  have hden : (8 : F) * pi * G * M ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (mul_pos (ofNat_pos (n := 8) (by decide)) hpi) hG) hM)
  unfold T_H S_BH; rw [mul_div_assoc, mul_one, div_mul_eq_mul_div,
    show (2 : F) * ((4 : F) * pi * G * M * M) = M * ((8 : F) * pi * G * M) by
      rw [show (8 : F) = (2 : F) * 4 from ofNat_mul 2 4]; ac_rfl,
    mul_div_cancel M hden]

/-- Hawking Area Theorem for mergers: `A_BH(M₁ + M₂) - (A_BH(M₁) + A_BH(M₂)) = 32π G² M₁ M₂ > 0`. -/
theorem hawking_area_theorem_merger (pi G M1 M2 : F)
    (hpi : 0 < pi) (hG : 0 < G) (hM1 : 0 < M1) (hM2 : 0 < M2) :
    A_BH pi G (M1 + M2) - (A_BH pi G M1 + A_BH pi G M2) =
      (32 : F) * pi * G * G * M1 * M2 ∧
    A_BH pi G M1 + A_BH pi G M2 < A_BH pi G (M1 + M2) := by
  have hdiff : A_BH pi G (M1 + M2) - (A_BH pi G M1 + A_BH pi G M2) =
      (32 : F) * pi * G * G * M1 * M2 := by
    unfold A_BH
    rw [show (16 : F) * pi * G * G * (M1 + M2) * (M1 + M2) =
        (32 : F) * pi * G * G * M1 * M2 +
        ((16 : F) * pi * G * G * M1 * M1 + (16 : F) * pi * G * G * M2 * M2) by
      rw [mul_assoc ((16 : F) * pi * G * G), sq_add_eq, left_distrib, left_distrib,
          show (32 : F) = (16 : F) * 2 from ofNat_mul 16 2]; ac_rfl,
      add_sub_cancel]
  refine ⟨hdiff, sub_pos.mp ?_⟩; rw [hdiff]
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (ofNat_pos (n := 32) (by decide)) hpi) hG) hG) hM1) hM2

/-- Exact merger radiation cap: `A_BH(M_f) ≥ A_BH(M₁) + A_BH(M₂)` forces `M_f² ≥ M₁² + M₂²`. -/
theorem hawking_merger_radiation_cap (pi G M1 M2 M_f : F) (hpi : 0 < pi) (hG : 0 < G)
    (hArea : A_BH pi G M1 + A_BH pi G M2 ≤ A_BH pi G M_f) :
    M1 * M1 + M2 * M2 ≤ M_f * M_f ∧
    M1 * M1 + M2 * M2 ≤ (M1 + M2 - (M1 + M2 - M_f)) * (M1 + M2 - (M1 + M2 - M_f)) := by
  have hc : 0 < (16 : F) * pi * G * G :=
    mul_pos (mul_pos (mul_pos (ofNat_pos (n := 16) (by decide)) hpi) hG) hG
  unfold A_BH at hArea
  rw [mul_assoc ((16 : F) * pi * G * G) M1 M1, mul_assoc ((16 : F) * pi * G * G) M2 M2,
      mul_assoc ((16 : F) * pi * G * G) M_f M_f, ← left_distrib] at hArea
  have hsq := le_of_mul_le_mul_left hArea hc
  have hrad : M1 + M2 - (M1 + M2 - M_f) = M_f := by
    rw [sub_eq_add_neg, neg_sub, sub_eq_add_neg, add_comm M_f, ← add_assoc, add_right_neg, zero_add]
  exact ⟨hsq, by rw [hrad]; exact hsq⟩

/-- Equal-mass merger specialization: `A_BH(M_f) ≥ 2 A_BH(M)` implies `2 M² ≤ M_f²`. -/
theorem hawking_equal_mass_merger_cap (pi G M M_f : F) (hpi : 0 < pi) (hG : 0 < G)
    (hArea : A_BH pi G M + A_BH pi G M ≤ A_BH pi G M_f) : (2 : F) * (M * M) ≤ M_f * M_f := by
  rw [two_eq_one_add_one, right_distrib, one_mul]
  exact (hawking_merger_radiation_cap pi G M M M_f hpi hG hArea).1

/-- Rational equal-mass radiation efficiency ceiling: `(7/5)² = 49/25 < 2` forces
    `M_f > (7/5) M` and radiated fraction `(2M - M_f) / (2M) < 3/10`. -/
theorem hawking_equal_mass_efficiency_lt_three_tenths (pi G M M_f : F)
    (hpi : 0 < pi) (hG : 0 < G) (hM : 0 < M) (hMf : 0 < M_f)
    (hArea : A_BH pi G M + A_BH pi G M ≤ A_BH pi G M_f) :
    ((7 : F) / (5 : F)) * M < M_f ∧
    ((2 : F) * M - M_f) / ((2 : F) * M) < (3 : F) / (10 : F) := by
  have h5 : (0 : F) < 5 := ofNat_pos (n := 5) (by decide)
  have h25 : (0 : F) < 25 := ofNat_pos (n := 25) (by decide)
  have hsq := hawking_equal_mass_merger_cap pi G M M_f hpi hG hArea
  have hMf_gt : ((7 : F) / (5 : F)) * M < M_f := lt_of_not_ge fun hle => by
    have h75M := mul_pos (div_pos (ofNat_pos (n := 7) (by decide)) h5) hM
    have hmul := mul_le_mul_of_nonneg_left
      (le_trans hsq (le_trans (mul_le_mul_of_nonneg_left hle (le_of_lt hMf))
                              (mul_le_mul_of_nonneg_right hle (le_of_lt h75M)))) (le_of_lt h25)
    rw [show (25 : F) * ((2 : F) * (M * M)) = (50 : F) * (M * M) by
          rw [show (50 : F) = (25 : F) * 2 from ofNat_mul 25 2]; ac_rfl,
        show (25 : F) * ((((7 : F) / (5 : F)) * M) * (((7 : F) / (5 : F)) * M)) = (49 : F) * (M * M) by
          rw [show (25 : F) * ((((7 : F) / (5 : F)) * M) * (((7 : F) / (5 : F)) * M)) =
              (((7 : F) / (5 : F)) * 5) * (((7 : F) / (5 : F)) * 5) * (M * M) by
                rw [show (25 : F) = (5 : F) * 5 from ofNat_mul 5 5]; ac_rfl,
              div_mul_cancel 7 (ne_of_gt h5), show (49 : F) = (7 : F) * 7 from ofNat_mul 7 7]] at hmul
    exact not_le_of_gt (mul_lt_mul_of_pos_right (lt_add_of_pos_right (a := (49 : F)) zero_lt_one) (mul_pos hM hM)) hmul
  refine ⟨hMf_gt, ?_⟩
  have hsub : (2 : F) * M - M_f < ((3 : F) / (5 : F)) * M := by
    have h1 := add_lt_add_left ((2 : F) * M) (neg_lt_neg hMf_gt)
    rw [← sub_eq_add_neg, ← sub_eq_add_neg,
        show (2 : F) * M - ((7 : F) / (5 : F)) * M = ((3 : F) / (5 : F)) * M by
          rw [← sub_mul]; congr 1; apply mul_right_cancel (ne_of_gt h5)
          rw [sub_mul, div_mul_cancel _ (ne_of_gt h5), div_mul_cancel _ (ne_of_gt h5),
              show (2 : F) * 5 = 10 from (ofNat_mul 2 5).symm,
              show (10 : F) = 3 + 7 from ofNat_add 3 7, add_sub_cancel]] at h1
    exact h1
  have hdiv := mul_lt_mul_of_pos_right hsub (inv_pos (mul_pos zero_lt_two hM))
  rw [← div_eq_mul_inv, show (((3 : F) / (5 : F)) * M) * Field.inv ((2 : F) * M) = (3 : F) / (10 : F) by
    rw [div_eq_mul_inv, div_eq_mul_inv, show (10 : F) = (5 : F) * 2 from ofNat_mul 5 2, inv_mul, inv_mul,
        show (3 : F) * Field.inv 5 * M * (Field.inv 2 * Field.inv M) =
            (3 : F) * (Field.inv 5 * Field.inv 2) * (M * Field.inv M) by ac_rfl,
        mul_inv_cancel (ne_of_gt hM), mul_one]] at hdiv
  exact hdiv

/-- Macroscopic GR convergence of Hawking temperature: `∀ ε > 0, ∃ M₀ > 0, ∀ M > M₀, 0 < T_H(M) < ε`. -/
theorem hawking_classical_gr_temp_vanishes (pi G eps : F)
    (hpi : 0 < pi) (hG : 0 < G) (heps : 0 < eps) :
    ∃ M0 : F, 0 < M0 ∧ ∀ M : F, M0 < M → 0 < T_H pi G M ∧ T_H pi G M < eps := by
  have hc : 0 < (8 : F) * pi * G := mul_pos (mul_pos (ofNat_pos (n := 8) (by decide)) hpi) hG
  have hM0 : 0 < (1 : F) / ((8 : F) * pi * G * eps) := div_pos zero_lt_one (mul_pos hc heps)
  refine ⟨(1 : F) / ((8 : F) * pi * G * eps), hM0, fun M hM => ?_⟩
  have hMpos := lt_trans hM0 hM; refine ⟨T_H_pos hpi hG hMpos, ?_⟩
  have h1 := mul_lt_mul_of_pos_left hM (mul_pos hc heps)
  rw [mul_div_cancel_left 1 (ne_of_gt (mul_pos hc heps))] at h1
  have h2 := mul_lt_mul_of_pos_right h1 (inv_pos (mul_pos hc hMpos))
  rw [one_mul, show ((8 : F) * pi * G * eps * M) * Field.inv ((8 : F) * pi * G * M) = eps by
    rw [show (8 : F) * pi * G * eps * M = eps * ((8 : F) * pi * G * M) by ac_rfl,
        mul_assoc, mul_inv_cancel (ne_of_gt (mul_pos hc hMpos)), mul_one]] at h2
  unfold T_H; rw [one_div]; exact h2

/-- Macroscopic GR convergence of Hawking luminosity: `∀ ε > 0, ∃ M₀ > 0, ∀ M > M₀, 0 < L_H(M) < ε`. -/
theorem hawking_classical_gr_flux_vanishes (c_SB pi G eps : F) (hc : 0 < c_SB) (heps : 0 < eps) :
    ∃ M0 : F, 0 < M0 ∧ ∀ M : F, M0 < M → 0 < L_H c_SB pi G M ∧ L_H c_SB pi G M < eps := by
  let M0 : F := (1 : F) + c_SB / eps
  have hM0 : 0 < M0 := add_pos zero_lt_one (div_pos hc heps)
  refine ⟨M0, hM0, fun M hM => ?_⟩
  have hMpos := lt_trans hM0 hM; refine ⟨L_H_pos hc hMpos, ?_⟩
  have hsq : M < M * M := by
    have h := mul_lt_mul_of_pos_right (lt_trans (lt_add_of_pos_right (div_pos hc heps)) hM) hMpos
    rw [one_mul] at h; exact h
  have hmul := mul_lt_mul_of_pos_right (lt_trans (lt_trans (lt_add_of_pos_left zero_lt_one) hM) hsq) heps
  rw [div_mul_cancel c_SB (ne_of_gt heps)] at hmul
  have hdiv := mul_lt_mul_of_pos_right hmul (inv_pos (mul_pos hMpos hMpos))
  rw [← div_eq_mul_inv, mul_comm (M * M) eps, mul_assoc eps,
      mul_inv_cancel (ne_of_gt (mul_pos hMpos hMpos)), mul_one] at hdiv; exact hdiv

/-- Simultaneous classical GR limit: a single mass threshold `M₀` forces both `T_H < ε` and `L_H < ε`. -/
theorem hawking_classical_gr_joint_limit (c_SB pi G eps : F)
    (hc : 0 < c_SB) (hpi : 0 < pi) (hG : 0 < G) (heps : 0 < eps) :
    ∃ M0 : F, 0 < M0 ∧ ∀ M : F, M0 < M →
      0 < T_H pi G M ∧ T_H pi G M < eps ∧ 0 < L_H c_SB pi G M ∧ L_H c_SB pi G M < eps := by
  rcases hawking_classical_gr_temp_vanishes pi G eps hpi hG heps with ⟨MT, hMTp, hMT⟩
  rcases hawking_classical_gr_flux_vanishes c_SB pi G eps hc heps with ⟨ML, hMLp, hML⟩
  refine ⟨MT + ML, add_pos hMTp hMLp, fun M hM => ?_⟩
  have h1 := hMT M (lt_trans (lt_add_of_pos_right hMLp) hM)
  have h2 := hML M (lt_trans (lt_add_of_pos_left hMTp) hM)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

end HorizonDefinitions
end QuantumGR
