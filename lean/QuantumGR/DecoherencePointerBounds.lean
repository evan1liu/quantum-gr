import QuantumGR.FieldAlgebra
import QuantumGR.Ehrenfest

/-!
# QuantumGR.DecoherencePointerBounds

Machine-checked formal verification of:
1. **Exact 2-State Pure-Dephasing Kraus Channel**:
   For `ℰ_p(ρ) = (1 - p) ρ + p Z ρ Z` with `Z = diag(1, -1)` over any `OrderedField F`:
   * `dephasing_trace_preserving`: `Tr(ℰ_p(ρ)) = Tr(ρ)`.
   * `dephasing_diagonal_invariant` / `dephasing_iter_diagonal_invariant`:
     pointer populations `(0, 0)` and `(1, 1)` are strictly invariant for all `k` steps.
   * `dephasing_offdiag_contraction`: `(ℰ_p(ρ))₀₁ = (1 - 2p) ρ₀₁` and `(ℰ_p^k(ρ))₀₁ = (1 - 2p)^k ρ₀₁`.
   * `dephasing_purity_decay`: For `ρ₀₀ = ρ₁₁ = 1/2` and `0 < p ≤ 1/2`,
     `Tr((ℰ_p^k(ρ))²) = 1/2 + 2 (1 - 2p)^(2k) ρ₀₁ ρ₁₀ ≥ 1/2`, monotonically decaying in `k`.
2. **Semiclassical Averaging vs Entangled Branchwise Separation
   (`semiclassical_superposition_gap`, `convex_branch_superposition_gap`)**:
   For any odd symmetric force `F(x; x_s) = g(x_s - x)` on `x₁ = -d, x₂ = +d` (`f₀ = g(d) > 0`),
   `F_semi(0) = 0` while branchwise mean-squared / RMS acceleration is `F_ms = f₀² > 0` (`RMS = f₀ > 0`).
-/

namespace QuantumGR

section FieldPow

variable {F : Type u} [OrderedField F]

/-- Natural-number power `x^k` in `F`. -/
def fpow (x : F) : Nat → F
  | 0 => 1
  | k + 1 => fpow x k * x

theorem fpow_zero (x : F) : fpow x 0 = 1 := rfl
theorem fpow_succ (x : F) (k : Nat) : fpow x (k + 1) = fpow x k * x := rfl

theorem fpow_add (x : F) (m n : Nat) : fpow x (m + n) = fpow x m * fpow x n := by
  induction n with
  | zero => rw [Nat.add_zero, fpow_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, fpow_succ, fpow_succ, ih, mul_assoc]

theorem fpow_two_mul (x : F) (k : Nat) : fpow x (2 * k) = fpow x k * fpow x k := by
  rw [show 2 * k = k + k by omega, fpow_add]

theorem fpow_nonneg {x : F} (hx : 0 ≤ x) (k : Nat) : 0 ≤ fpow x k := by
  induction k with
  | zero => exact zero_le_one
  | succ m ih => exact mul_nonneg ih hx

theorem fpow_antitone_step {x : F} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : Nat) :
    fpow x (k + 1) ≤ fpow x k := by
  rw [fpow_succ]
  have h := mul_le_mul_of_nonneg_left hx1 (fpow_nonneg hx0 k)
  rw [mul_one] at h; exact h

end FieldPow

section PureDephasing

variable {F : Type u} [OrderedField F]

/-- Pauli `Z = diag(1, -1)`. -/
def pauliZ : Mat 2 F
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => -1
  | _, _ => 0

/-- Pure-dephasing Kraus channel `ℰ_p(ρ) = (1 - p) ρ + p Z ρ Z`. -/
def dephase (p : F) (ρ : Mat 2 F) : Mat 2 F :=
  matAdd (matSmul (1 - p) ρ) (matSmul p (matMul (matMul pauliZ ρ) pauliZ))

/-- `k`-step iterated pure-dephasing channel `ℰ_p^k(ρ)`. -/
def dephaseIter (p : F) : Nat → Mat 2 F → Mat 2 F
  | 0, ρ => ρ
  | k + 1, ρ => dephase p (dephaseIter p k ρ)

private theorem finSum2_expand (f : Fin 2 → F) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  simp only [finSum_succ, finSum_zero_n, zero_add]; rfl

private theorem z_conj_00 (ρ : Mat 2 F) :
    matMul (matMul pauliZ ρ) pauliZ ⟨0, by omega⟩ ⟨0, by omega⟩ = ρ ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  unfold matMul; simp only [finSum2_expand, pauliZ, one_mul, mul_one, zero_mul, mul_zero, add_zero]

private theorem z_conj_11 (ρ : Mat 2 F) :
    matMul (matMul pauliZ ρ) pauliZ ⟨1, by omega⟩ ⟨1, by omega⟩ = ρ ⟨1, by omega⟩ ⟨1, by omega⟩ := by
  unfold matMul
  simp only [finSum2_expand, pauliZ, zero_mul, mul_zero, neg_zero, zero_add, neg_mul, mul_neg, one_mul, mul_one, neg_neg]

private theorem z_conj_01 (ρ : Mat 2 F) :
    matMul (matMul pauliZ ρ) pauliZ ⟨0, by omega⟩ ⟨1, by omega⟩ = -ρ ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  unfold matMul; simp only [finSum2_expand, pauliZ, one_mul, zero_mul, mul_zero, add_zero, zero_add, mul_neg, mul_one]

private theorem z_conj_10 (ρ : Mat 2 F) :
    matMul (matMul pauliZ ρ) pauliZ ⟨1, by omega⟩ ⟨0, by omega⟩ = -ρ ⟨1, by omega⟩ ⟨0, by omega⟩ := by
  unfold matMul; simp only [finSum2_expand, pauliZ, zero_mul, mul_zero, neg_zero, zero_add, add_zero, neg_mul, one_mul, mul_one]

/-- Pointer populations `(0, 0)` and `(1, 1)` are strictly invariant under `ℰ_p`. -/
theorem dephasing_diagonal_invariant (p : F) (ρ : Mat 2 F) :
    dephase p ρ ⟨0, by omega⟩ ⟨0, by omega⟩ = ρ ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
    dephase p ρ ⟨1, by omega⟩ ⟨1, by omega⟩ = ρ ⟨1, by omega⟩ ⟨1, by omega⟩ := by
  have hcombine : ∀ a : F, (1 - p) * a + p * a = a := fun a => by
    rw [← right_distrib, sub_add_cancel, one_mul]
  exact ⟨by unfold dephase matAdd matSmul; rw [z_conj_00]; exact hcombine _,
         by unfold dephase matAdd matSmul; rw [z_conj_11]; exact hcombine _⟩

/-- Pointer populations are conserved across any `k` dephasing steps. -/
theorem dephasing_iter_diagonal_invariant (p : F) (k : Nat) (ρ : Mat 2 F) :
    dephaseIter p k ρ ⟨0, by omega⟩ ⟨0, by omega⟩ = ρ ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
    dephaseIter p k ρ ⟨1, by omega⟩ ⟨1, by omega⟩ = ρ ⟨1, by omega⟩ ⟨1, by omega⟩ := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    have hstep := dephasing_diagonal_invariant p (dephaseIter p m ρ)
    exact ⟨by rw [dephaseIter, hstep.1, ih.1], by rw [dephaseIter, hstep.2, ih.2]⟩

/-- The pure-dephasing Kraus channel is trace-preserving: `Tr(ℰ_p(ρ)) = Tr(ρ)`. -/
theorem dephasing_trace_preserving (p : F) (ρ : Mat 2 F) :
    matTrace (dephase p ρ) = matTrace ρ := by
  unfold matTrace
  rw [finSum2_expand, finSum2_expand]
  have hdiag := dephasing_diagonal_invariant p ρ
  rw [hdiag.1, hdiag.2]

/-- Off-diagonal coherence contraction: 1-step factor `(1 - 2p)` and `k`-step factor `(1 - 2p)^k`. -/
theorem dephasing_offdiag_contraction (p : F) (ρ : Mat 2 F) :
    (dephase p ρ ⟨0, by omega⟩ ⟨1, by omega⟩ =
        (1 - (2 : F) * p) * ρ ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
     dephase p ρ ⟨1, by omega⟩ ⟨0, by omega⟩ =
        (1 - (2 : F) * p) * ρ ⟨1, by omega⟩ ⟨0, by omega⟩) ∧
    (∀ k : Nat,
      dephaseIter p k ρ ⟨0, by omega⟩ ⟨1, by omega⟩ =
        fpow (1 - (2 : F) * p) k * ρ ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      dephaseIter p k ρ ⟨1, by omega⟩ ⟨0, by omega⟩ =
        fpow (1 - (2 : F) * p) k * ρ ⟨1, by omega⟩ ⟨0, by omega⟩) := by
  have h1step : ∀ (σ : Mat 2 F),
      dephase p σ ⟨0, by omega⟩ ⟨1, by omega⟩ =
        (1 - (2 : F) * p) * σ ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      dephase p σ ⟨1, by omega⟩ ⟨0, by omega⟩ =
        (1 - (2 : F) * p) * σ ⟨1, by omega⟩ ⟨0, by omega⟩ := by
    intro σ
    have hcoeff : ∀ a : F, (1 - p) * a + p * (-a) = (1 - (2 : F) * p) * a := fun a => by
      rw [mul_neg, ← sub_eq_add_neg, ← sub_mul]; congr 1
      rw [two_eq_one_add_one, right_distrib, one_mul, sub_eq_add_neg, sub_eq_add_neg,
          sub_eq_add_neg, neg_add, add_assoc]
    exact ⟨by unfold dephase matAdd matSmul; rw [z_conj_01]; exact hcoeff _,
           by unfold dephase matAdd matSmul; rw [z_conj_10]; exact hcoeff _⟩
  refine ⟨h1step ρ, ?_⟩
  intro k
  induction k with
  | zero => simp only [dephaseIter, fpow_zero, one_mul, and_self]
  | succ m ih =>
    have hs := h1step (dephaseIter p m ρ)
    exact ⟨by rw [dephaseIter, hs.1, ih.1, fpow_succ, ← mul_assoc, mul_comm (1 - 2 * p), mul_assoc],
           by rw [dephaseIter, hs.2, ih.2, fpow_succ, ← mul_assoc, mul_comm (1 - 2 * p), mul_assoc]⟩

/-- Exact purity decay for balanced pointer populations (`ρ₀₀ = ρ₁₁ = 1/2`, `0 < p ≤ 1/2`):
    `Tr((ℰ_p^k(ρ))²) = 1/2 + 2 (1 - 2p)^(2k) ρ₀₁ ρ₁₀ ≥ 1/2`, monotonically non-increasing in `k`. -/
theorem dephasing_purity_decay (p : F) (ρ : Mat 2 F) (k : Nat)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / (2 : F))
    (h00 : ρ ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 / (2 : F))
    (h11 : ρ ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 / (2 : F))
    (hcoh : 0 ≤ ρ ⟨0, by omega⟩ ⟨1, by omega⟩ * ρ ⟨1, by omega⟩ ⟨0, by omega⟩) :
    let σk := dephaseIter p k ρ
    let σk1 := dephaseIter p (k + 1) ρ
    matTrace (matMul σk σk) =
      1 / (2 : F) + (2 : F) * fpow (1 - (2 : F) * p) (2 * k) *
        (ρ ⟨0, by omega⟩ ⟨1, by omega⟩ * ρ ⟨1, by omega⟩ ⟨0, by omega⟩) ∧
    1 / (2 : F) ≤ matTrace (matMul σk σk) ∧
    matTrace (matMul σk1 σk1) ≤ matTrace (matMul σk σk) := by
  have hformula : ∀ m : Nat,
      matTrace (matMul (dephaseIter p m ρ) (dephaseIter p m ρ)) =
        1 / (2 : F) + (2 : F) * fpow (1 - (2 : F) * p) (2 * m) *
          (ρ ⟨0, by omega⟩ ⟨1, by omega⟩ * ρ ⟨1, by omega⟩ ⟨0, by omega⟩) := by
    intro m
    have hd := dephasing_iter_diagonal_invariant p m ρ
    have ho := (dephasing_offdiag_contraction p ρ).2 m
    unfold matTrace matMul; simp only [finSum2_expand]
    rw [hd.1, hd.2, h00, h11, ho.1, ho.2]
    let r : F := fpow (1 - (2 : F) * p) m
    let b : F := ρ ⟨0, by omega⟩ ⟨1, by omega⟩
    let c : F := ρ ⟨1, by omega⟩ ⟨0, by omega⟩
    have hquarter : (1 / (2 : F)) * (1 / (2 : F)) + (1 / (2 : F)) * (1 / (2 : F)) = 1 / (2 : F) := by
      apply mul_right_cancel two_ne_zero
      rw [right_distrib, mul_assoc, div_mul_cancel (1 : F) two_ne_zero, mul_one,
          ← add_div, ← two_eq_one_add_one, div_self two_ne_zero]
    have hbc1 : (r * b) * (r * c) = (r * r) * (b * c) := by
      rw [mul_assoc, ← mul_assoc b r c, mul_comm b r, mul_assoc r b c, ← mul_assoc]
    have hbc2 : (r * c) * (r * b) = (r * r) * (b * c) := by
      rw [mul_assoc, ← mul_assoc c r b, mul_comm c r, mul_assoc r c b, mul_comm c b, ← mul_assoc]
    have h2rr : (r * r) * (b * c) + (r * r) * (b * c) = (2 : F) * (r * r) * (b * c) := by
      rw [mul_assoc (2 : F), two_eq_one_add_one, right_distrib, one_mul]
    rw [hbc1, hbc2, fpow_two_mul]
    change ((1 / (2 : F)) * (1 / (2 : F)) + (r * r) * (b * c)) +
           ((r * r) * (b * c) + (1 / (2 : F)) * (1 / (2 : F))) =
           1 / (2 : F) + (2 : F) * (r * r) * (b * c)
    rw [add_assoc, ← add_assoc ((r * r) * (b * c)) ((r * r) * (b * c)),
        add_comm ((r * r) * (b * c) + (r * r) * (b * c)) ((1 / (2 : F)) * (1 / (2 : F))),
        ← add_assoc, hquarter, h2rr]
  have h1m2p_nn : 0 ≤ 1 - (2 : F) * p := by
    have h := mul_le_mul_of_nonneg_left hp1 (le_of_lt zero_lt_two)
    rw [mul_div_cancel_left 1 two_ne_zero] at h
    exact sub_nonneg.mpr h
  have h1m2p_le1 : 1 - (2 : F) * p ≤ 1 := by
    have h := add_le_add_left (1 : F)
      (neg_nonpos_of_nonneg (mul_nonneg (le_of_lt zero_lt_two) (le_of_lt hp0)))
    rw [add_zero, ← sub_eq_add_neg] at h; exact h
  refine ⟨hformula k, ?_, ?_⟩
  · rw [hformula k]
    have h := add_le_add_left (1 / (2 : F))
      (mul_nonneg (mul_nonneg (le_of_lt zero_lt_two) (fpow_nonneg h1m2p_nn (2 * k))) hcoh)
    rw [add_zero] at h; exact h
  · rw [hformula (k + 1), hformula k]
    apply add_le_add_left
    have hstep : fpow (1 - (2 : F) * p) (2 * (k + 1)) ≤ fpow (1 - (2 : F) * p) (2 * k) :=
      le_trans (fpow_antitone_step h1m2p_nn h1m2p_le1 (2 * k + 1))
               (fpow_antitone_step h1m2p_nn h1m2p_le1 (2 * k))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hstep (le_of_lt zero_lt_two)) hcoh

end PureDephasing

section SemiclassicalGap

variable {F : Type u} [OrderedField F]

/-- Semiclassical Averaging vs Entangled Branchwise Superposition Gap:
    For any odd force `F(x; x_s) = g(x_s - x)` on symmetric sources `±d` (`f₀ = g(d) > 0`),
    `F_semi(0) = 0` while `F_ms = f₀² > 0`, every nonnegative `rms` (`rms² = F_ms`) equals `f₀ > 0`,
    and the Jensen gap satisfies `F_ms - F_semi(0)² = f₀² > 0`. -/
theorem semiclassical_superposition_gap (g : F → F) (d f0 : F)
    (hOdd : ∀ u : F, g (-u) = -g u) (hgd : g d = f0) (hf0 : 0 < f0) :
    let force : F → F → F := fun x xs => g (xs - x)
    let F_semi : F := (1 / (2 : F)) * (force 0 (-d) + force 0 d)
    let F_ms : F := (1 / (2 : F)) * (force 0 (-d) * force 0 (-d) + force 0 d * force 0 d)
    F_semi = 0 ∧ F_ms = f0 * f0 ∧ 0 < F_ms - F_semi * F_semi ∧
    (∀ rms : F, 0 ≤ rms → rms * rms = F_ms → rms = f0 ∧ 0 < rms) := by
  have hminus : g (-d - 0) = -f0 := by rw [sub_zero, hOdd, hgd]
  have hplus : g (d - 0) = f0 := by rw [sub_zero, hgd]
  have hSemi : (1 / (2 : F)) * (g (-d - 0) + g (d - 0)) = 0 := by
    rw [hminus, hplus, add_left_neg, mul_zero]
  have hMs : (1 / (2 : F)) * (g (-d - 0) * g (-d - 0) + g (d - 0) * g (d - 0)) = f0 * f0 := by
    rw [hminus, hplus, neg_mul_neg]
    have h2 : f0 * f0 + f0 * f0 = (2 : F) * (f0 * f0) := by
      rw [two_eq_one_add_one, right_distrib, one_mul]
    rw [h2, ← mul_assoc, div_mul_cancel 1 two_ne_zero, one_mul]
  refine ⟨hSemi, hMs, ?_, ?_⟩
  · rw [hMs, hSemi, mul_zero, sub_zero]; exact mul_pos hf0 hf0
  · intro rms hrms_nn hrms_sq
    rw [hMs] at hrms_sq
    have hdiff : (rms - f0) * (rms + f0) = 0 := by
      rw [sub_mul, left_distrib, left_distrib, mul_comm f0 rms]
      let A := rms * rms; let B := rms * f0; let C := f0 * f0
      change (A + B) - (B + C) = 0
      rw [sub_eq_add_neg, neg_add, add_assoc, ← add_assoc B (-B) (-C),
          add_right_neg, zero_add, ← sub_eq_add_neg]
      change rms * rms - f0 * f0 = 0
      rw [hrms_sq, sub_self]
    have heq : rms = f0 := sub_eq_zero_iff.mp
      ((mul_eq_zero.mp hdiff).resolve_right (ne_of_gt (add_pos_of_nonneg_of_pos hrms_nn hf0)))
    exact ⟨heq, by rw [heq]; exact hf0⟩

/-- Strictly convex quadratic potential Jensen gap on symmetric branches `±d` (`a, d > 0`):
    `½ (Φ(-d) + Φ(d)) - Φ(½(-d + d)) = a d² > 0`. -/
theorem convex_branch_superposition_gap (a b c d : F) (ha : 0 < a) (hd : 0 < d) :
    let Φ : F → F := fun x => a * (x * x) + b * x + c
    (1 / (2 : F)) * (Φ (-d) + Φ d) - Φ ((1 / (2 : F)) * (-d + d)) = a * (d * d) ∧
    0 < (1 / (2 : F)) * (Φ (-d) + Φ d) - Φ ((1 / (2 : F)) * (-d + d)) := by
  have hmid : (1 / (2 : F)) * (-d + d) = 0 := by rw [add_left_neg, mul_zero]
  have hcalc : (1 / (2 : F)) *
      ((a * ((-d) * (-d)) + b * (-d) + c) + (a * (d * d) + b * d + c)) -
      (a * (0 * 0) + b * 0 + c) = a * (d * d) := by
    rw [neg_mul_neg, mul_neg, mul_zero, mul_zero, mul_zero, add_zero, zero_add]
    have hsum : (a * (d * d) + -(b * d) + c) + (a * (d * d) + b * d + c) =
        (2 : F) * (a * (d * d) + c) := by
      have h1 : (a * (d * d) + -(b * d) + c) + (a * (d * d) + b * d + c) =
          (a * (d * d) + c) + (a * (d * d) + c) := by
        let X := a * (d * d); let Y := b * d
        change (X + -Y + c) + (X + Y + c) = (X + c) + (X + c)
        rw [add_assoc X (-Y) c, add_comm (-Y) c, ← add_assoc X c (-Y),
            add_assoc X Y c, add_comm Y c, ← add_assoc X c Y,
            add_assoc (X + c) (-Y), ← add_assoc (-Y) (X + c) Y,
            add_comm (-Y) (X + c), add_assoc (X + c) (-Y) Y, add_left_neg, add_zero]
      rw [h1, two_eq_one_add_one, right_distrib, one_mul]
    rw [hsum, ← mul_assoc, div_mul_cancel 1 two_ne_zero, one_mul, add_sub_cancel]
  have hres : (1 / (2 : F)) *
      ((a * ((-d) * (-d)) + b * (-d) + c) + (a * (d * d) + b * d + c)) -
      (a * (((1 / (2 : F)) * (-d + d)) * ((1 / (2 : F)) * (-d + d))) +
       b * ((1 / (2 : F)) * (-d + d)) + c) = a * (d * d) := by rw [hmid]; exact hcalc
  exact ⟨hres, by rw [hres]; exact mul_pos ha (mul_pos hd hd)⟩

end SemiclassicalGap

end QuantumGR
