import QuantumGR.FieldAlgebra
import QuantumGR.DiscreteReggeGaussBonnet

/-!
# QuantumGR.PageCurveAndQuantumJeans

Machine-checked foundations for Wave 6 over any `OrderedField F` (zero `sorry`, zero custom axioms):
1. Black-Hole QES / Island Page Curve bounds: unitarity (`S(0) = S(N) = 0`), pure-state symmetry
   `S(N - k) = S(k)`, universal ceiling `S(k) ≤ N/2`, exact Page peak at `k = N/2`, and strict
   post-Page Hawking information deficit `k - S(k) = 2 k - N > 0`.
2. Quantum Horizon GW Echo cavity delay `Δt_echo = 2 (L_cav + r_*^LR)`: strict monotonicity,
   light-ring-independent differential scaling, and unbounded delay (`L_cav → ∞`) recovering
   classical GR's absorbing-horizon QNM ringdown.
3. Fuzzy DM Quantum Jeans dispersion criterion (growth vs quantum-pressure suppression) and
   exact quasi-static `f(R)` cosmology lensing theorem: conformal invariance forces
   `Σ_{fR}(q²) = μ_{fR}(q²) · (1 + η_{fR}(q²)) / 2 = 1` identically for ALL `q² ≥ 0`, with
   `1 ≤ μ < 4/3` and `1/2 < η ≤ 1`.
-/

namespace QuantumGR

section Wave6Theorems

variable {F : Type u} [OrderedField F]

local instance : Std.Associative (α := F) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := F) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := F) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := F) (· * ·) := ⟨mul_comm⟩

-- ============================================================================
-- 1. Black-Hole QES / Island Page Curve Bounds (Exp 17)
-- ============================================================================

/-- Quantum Extremal Surface (QES / Island) entropy `min(k, N - k)` in bits. -/
noncomputable def qesEntropy (k N : F) : F :=
  open Classical in if k ≤ N - k then k else N - k

/-- QES entropy is nonnegative for `0 ≤ k ≤ N`. -/
theorem qes_nonneg {k N : F} (hk0 : 0 ≤ k) (hkN : k ≤ N) : 0 ≤ qesEntropy k N := by
  unfold qesEntropy
  split
  · exact hk0
  · exact sub_nonneg.mpr hkN

/-- Initial radiation entropy vanishes (`S_QES(0, N) = 0` for `0 ≤ N`). -/
theorem qes_zero_start {N : F} (hN : 0 ≤ N) : qesEntropy 0 N = 0 := by
  unfold qesEntropy
  rw [sub_zero]; split
  · rfl
  · rename_i h; exact absurd hN h

/-- **Unitary Evaporation Endpoint:** Final radiation entropy vanishes (`S_QES(N, N) = 0`). -/
theorem qes_zero_end_unitary {N : F} (hN : 0 ≤ N) : qesEntropy N N = 0 := by
  unfold qesEntropy
  rw [sub_self]; split
  · rename_i h; exact le_antisymm h hN
  · rfl

/-- **Pure-State Bipartite Page Symmetry:** `S_QES(N - k, N) = S_QES(k, N)`. -/
theorem qes_symmetry (k N : F) : qesEntropy (N - k) N = qesEntropy k N := by
  have hsub : N - (N - k) = k := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_right_neg, zero_add]
  unfold qesEntropy; rw [hsub]
  split <;> split
  · rename_i h1 h2; exact le_antisymm h1 h2
  · rfl
  · rfl
  · rename_i h1 h2; exact absurd (le_of_lt (lt_of_not_ge h1)) h2

/-- Page curve never exceeds the Hawking thermal entropy `k`. -/
theorem qes_le_hawking (k N : F) : qesEntropy k N ≤ k := by
  unfold qesEntropy
  split
  · exact le_refl k
  · rename_i h; exact le_of_lt (lt_of_not_ge h)

/-- **Universal Page Ceiling:** `S_QES(k, N) ≤ N / 2` for every emitted fraction `k`. -/
theorem qes_le_half_N (k N : F) : qesEntropy k N ≤ N / (2 : F) := by
  unfold qesEntropy
  rw [le_div_iff zero_lt_two]
  split
  · rename_i h
    have h1 := add_le_add_left k h
    rw [sub_eq_add_neg, show k + (N + -k) = N by
      calc k + (N + -k) = N + (k + -k) := by ac_rfl
        _ = N := by rw [add_right_neg, add_zero]] at h1
    rwa [show k * (2 : F) = k + k by rw [mul_comm, two_eq_one_add_one, right_distrib, one_mul]]
  · rename_i h
    have hlt : N - k < k := lt_of_not_ge h
    have h1 := add_lt_add_left (N - k) hlt
    rw [show (N - k) + k = N from sub_add_cancel N k] at h1
    rw [show (N - k) * (2 : F) = (N - k) + (N - k) by
      rw [mul_comm, two_eq_one_add_one, right_distrib, one_mul]]
    exact le_of_lt h1

/-- **Exact Page Turnaround Peak:** `S_QES(N / 2, N) = N / 2`. -/
theorem qes_peak_at_half (N : F) : qesEntropy (N / (2 : F)) N = N / (2 : F) := by
  have hhalf : N - N / (2 : F) = N / (2 : F) := by
    have hsum : N / (2 : F) + N / (2 : F) = N := by
      rw [← add_div, show N + N = N * (2 : F) by
            rw [mul_comm, two_eq_one_add_one, right_distrib, one_mul],
          mul_div_cancel N two_ne_zero]
    calc N - N / (2 : F) = (N / (2 : F) + N / (2 : F)) - N / (2 : F) := by rw [hsum]
      _ = N / (2 : F) := add_sub_cancel _ _
  unfold qesEntropy; rw [hhalf]; split
  · rfl
  · rename_i h; exact absurd (le_refl _) h

/-- **Post-Page Hawking Unitarity Breakdown:**
    For `N / 2 < k`, `S_QES(k, N) < k` and the Hawking deficit equals `k - S_QES(k, N) = 2 k - N > 0`. -/
theorem hawking_post_page_breakdown {k N : F} (hpost : N / (2 : F) < k) :
    qesEntropy k N < k ∧ k - qesEntropy k N = (2 : F) * k - N ∧ 0 < (2 : F) * k - N := by
  have h2k : N < (2 : F) * k := by
    have h1 := mul_lt_mul_of_pos_left hpost zero_lt_two
    rwa [mul_div_cancel_left N two_ne_zero] at h1
  have hnk : N - k < k := by
    have h1 := add_lt_add_right (-k) h2k
    rw [show (2 : F) * k + -k = k by
      rw [two_eq_one_add_one, right_distrib, one_mul, add_assoc, add_right_neg, add_zero]] at h1
    exact h1
  have hq : qesEntropy k N = N - k := by
    unfold qesEntropy; split
    · rename_i h; exact absurd h (not_le_of_gt hnk)
    · rfl
  rw [hq]
  have hdef : k - (N - k) = (2 : F) * k - N := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, sub_eq_add_neg,
        two_eq_one_add_one, right_distrib, one_mul]; ac_rfl
  exact ⟨hnk, hdef, sub_pos.mpr h2k⟩

-- ============================================================================
-- 2. Quantum Horizon GW Echo Cavity Delay Scaling (Exp 17)
-- ============================================================================

/-- Round-trip tortoise echo cavity delay `Δt_echo = 2 (L_cav + r_*^LR)`. -/
def echoDelay (L_cav r_lr : F) : F := (2 : F) * (L_cav + r_lr)

/-- Echo delay is positive for positive cavity depth and light-ring coordinate. -/
theorem echoDelay_pos {L_cav r_lr : F} (hL : 0 < L_cav) (hr : 0 < r_lr) :
    0 < echoDelay L_cav r_lr :=
  mul_pos zero_lt_two (add_pos hL hr)

/-- Echo delay increases strictly with quantum horizon wall depth `L_cav`. -/
theorem echoDelay_strict_mono {L1 L2 r_lr : F} (h : L1 < L2) :
    echoDelay L1 r_lr < echoDelay L2 r_lr :=
  mul_lt_mul_of_pos_left (add_lt_add_right r_lr h) zero_lt_two

/-- Differential echo scaling `Δt(L₂) - Δt(L₁) = 2 (L₂ - L₁)` is independent of `r_*^LR`. -/
theorem echoDelay_diff_eq (L1 L2 r_lr : F) :
    echoDelay L2 r_lr - echoDelay L1 r_lr = (2 : F) * (L2 - L1) := by
  unfold echoDelay
  rw [left_distrib, left_distrib, mul_sub, sub_eq_add_neg, sub_eq_add_neg, neg_add]
  calc (2 : F) * L2 + (2 : F) * r_lr + (-((2 : F) * L1) + -((2 : F) * r_lr))
      = ((2 : F) * L2 + -((2 : F) * L1)) + ((2 : F) * r_lr + -((2 : F) * r_lr)) := by ac_rfl
    _ = (2 : F) * L2 + -((2 : F) * L1) := by rw [add_right_neg, add_zero]

/-- **Classical GR Absorbing-Horizon Recovery (`L_cav → ∞`):**
    For any finite observation window `T > 0`, a sufficiently close-to-horizon wall delays the
    first echo past `T`, recovering classical GR's pure quasinormal ringdown. -/
theorem echoDelay_classical_gr_limit {T r_lr : F} (hT : 0 < T) (hr : 0 < r_lr) :
    ∃ L_cav : F, 0 < L_cav ∧ T < echoDelay L_cav r_lr := by
  refine ⟨T, hT, ?_⟩
  unfold echoDelay
  have h1 : T < T + r_lr := by
    have h := add_lt_add_left T hr; rwa [add_zero] at h
  have h2 : T + r_lr < (2 : F) * (T + r_lr) := by
    rw [two_eq_one_add_one, right_distrib, one_mul]
    have h := add_lt_add_left (T + r_lr) (add_pos hT hr); rwa [add_zero] at h
  exact lt_trans h1 h2

-- ============================================================================
-- 3. Fuzzy DM Quantum Jeans & f(R) Gravitational Slip Lensing Invariance (Exp 18)
-- ============================================================================

/-- Net Jeans restoring force `k_Q⁴ - (3/2) Ω_m H²`: negative = gravitational collapse,
    positive = quantum-pressure stabilization (suppressing small-scale structure). -/
def jeansDriver (kQ4 omegaG : F) : F := kQ4 - omegaG

/-- Mode grows gravitationally iff quantum pressure lies below gravity (`k_Q⁴ < ω_G`). -/
theorem jeans_growth_iff (kQ4 omegaG : F) :
    jeansDriver kQ4 omegaG < 0 ↔ kQ4 < omegaG := by
  unfold jeansDriver
  constructor
  · intro h
    have h1 := add_lt_add_right omegaG h
    rwa [sub_add_cancel, zero_add] at h1
  · intro h
    have h1 := add_lt_add_right (-omegaG) h
    rwa [add_right_neg] at h1

/-- Classical CDM limit (`m → ∞ ⟹ k_Q⁴ = 0`) is gravitationally unstable at ALL scales. -/
theorem cdm_limit_always_grows {omegaG : F} (hG : 0 < omegaG) :
    jeansDriver 0 omegaG < 0 :=
  (jeans_growth_iff 0 omegaG).mpr hG

/-- Quasi-static `f(R)` dynamical gravity boost `μ(q²) = (1 + (4/3) q²) / (1 + q²)`. -/
def mu_fR (q2 : F) : F := (1 + ((4 : F) / (3 : F)) * q2) / (1 + q2)

/-- Quasi-static `f(R)` gravitational slip `η(q²) = Ψ / Φ = (1 + (2/3) q²) / (1 + (4/3) q²)`. -/
def eta_fR (q2 : F) : F := (1 + ((2 : F) / (3 : F)) * q2) / (1 + ((4 : F) / (3 : F)) * q2)

/-- Quasi-static `f(R)` weak-lensing parameter `Σ(q²) = μ(q²) · (1 + η(q²)) / 2`. -/
def sigma_fR (q2 : F) : F := mu_fR q2 * ((1 + eta_fR q2) / (2 : F))

/-- **Exact `f(R)` Weak-Lensing Conformal Invariance Theorem (`Σ_{fR}(q²) ≡ 1`):**
    For EVERY comoving scale `q² ≥ 0`, `f(R)` gravity leaves light bending (`Σ = 1`) unchanged
    while boosting dynamical clustering (`μ → 4/3`) and suppressing slip (`η → 1/2`). -/
theorem fR_lensing_sigma_invariant {q2 : F} (hq : 0 ≤ q2) :
    sigma_fR q2 = 1 := by
  have h3 : (0 : F) < 3 := ofNat_pos (by decide)
  have h43 : (0 : F) < (4 : F) / (3 : F) := div_pos (ofNat_pos (by decide)) h3
  have hden1 : 1 + q2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hq)
  have hden2 : 1 + ((4 : F) / (3 : F)) * q2 ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (le_of_lt h43) hq))
  have h23_43 : ((4 : F) / (3 : F)) + ((2 : F) / (3 : F)) = (2 : F) := by
    rw [← add_div, show (4 : F) + (2 : F) = (6 : F) by
          rw [show (6 : F) = (2 : F) * (3 : F) from ofNat_mul 2 3,
              show (4 : F) = (2 : F) * (2 : F) from ofNat_mul 2 2,
              show (3 : F) = (2 : F) + 1 from ofNat_add_one 2, left_distrib, mul_one]]
    rw [show (6 : F) = (2 : F) * (3 : F) from ofNat_mul 2 3]
    exact mul_div_cancel (2 : F) (ne_of_gt h3)
  have hsum : (1 + ((4 : F) / (3 : F)) * q2) + (1 + ((2 : F) / (3 : F)) * q2) =
      (2 : F) * (1 + q2) := by
    calc (1 + ((4 : F) / (3 : F)) * q2) + (1 + ((2 : F) / (3 : F)) * q2)
        = (1 + 1) + (((4 : F) / (3 : F)) * q2 + ((2 : F) / (3 : F)) * q2) := by ac_rfl
      _ = (2 : F) + (((4 : F) / (3 : F)) + ((2 : F) / (3 : F))) * q2 := by
            rw [← two_eq_one_add_one, ← right_distrib]
      _ = (2 : F) + (2 : F) * q2 := by rw [h23_43]
      _ = (2 : F) * (1 + q2) := by rw [left_distrib, mul_one]
  have h1eta : 1 + eta_fR q2 = ((2 : F) * (1 + q2)) / (1 + ((4 : F) / (3 : F)) * q2) := by
    unfold eta_fR
    calc 1 + (1 + ((2 : F) / (3 : F)) * q2) / (1 + ((4 : F) / (3 : F)) * q2)
        = (1 + ((4 : F) / (3 : F)) * q2) / (1 + ((4 : F) / (3 : F)) * q2) +
          (1 + ((2 : F) / (3 : F)) * q2) / (1 + ((4 : F) / (3 : F)) * q2) := by rw [div_self hden2]
      _ = ((1 + ((4 : F) / (3 : F)) * q2) + (1 + ((2 : F) / (3 : F)) * q2)) /
            (1 + ((4 : F) / (3 : F)) * q2) := (add_div _ _ _).symm
      _ = ((2 : F) * (1 + q2)) / (1 + ((4 : F) / (3 : F)) * q2) := by rw [hsum]
  unfold sigma_fR mu_fR
  rw [h1eta, div_div, div_eq_mul_inv (1 + ((4 : F) / (3 : F)) * q2) (1 + q2),
      div_eq_mul_inv ((2 : F) * (1 + q2)), inv_mul]
  calc (1 + ((4 : F) / (3 : F)) * q2) * Field.inv (1 + q2) *
        ((2 : F) * (1 + q2) * (Field.inv (1 + ((4 : F) / (3 : F)) * q2) * Field.inv (2 : F)))
      = ((1 + ((4 : F) / (3 : F)) * q2) * Field.inv (1 + ((4 : F) / (3 : F)) * q2)) *
        (((1 + q2) * Field.inv (1 + q2)) * ((2 : F) * Field.inv (2 : F))) := by ac_rfl
    _ = 1 * (1 * 1) := by rw [mul_inv_cancel hden2, mul_inv_cancel hden1, mul_inv_cancel two_ne_zero]
    _ = 1 := by rw [mul_one, mul_one]

/-- Exact IR recovery of Einstein GR (`q² = 0 ⟹ μ = 1, η = 1`). -/
theorem fR_gr_recovery_ir : mu_fR (0 : F) = 1 ∧ eta_fR (0 : F) = 1 := by
  unfold mu_fR eta_fR
  rw [mul_zero, mul_zero, add_zero, div_one]
  exact ⟨rfl, rfl⟩

/-- Exact `f(R)` lensing-to-dynamics slip ratio equals `1 / μ_{fR}(q²)`. -/
theorem fR_lensing_over_dyn_eq_inv_mu {q2 : F} (hq : 0 ≤ q2) :
    (1 + eta_fR q2) / (2 : F) = (1 : F) / mu_fR q2 := by
  have h3 : (0 : F) < 3 := ofNat_pos (by decide)
  have h43 : (0 : F) < (4 : F) / (3 : F) := div_pos (ofNat_pos (by decide)) h3
  have hmu_pos : 0 < mu_fR q2 := by
    unfold mu_fR
    exact div_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (le_of_lt h43) hq))
                  (add_pos_of_pos_of_nonneg zero_lt_one hq)
  have hsig := fR_lensing_sigma_invariant hq
  unfold sigma_fR at hsig
  have h1 := congrArg (Field.inv (mu_fR q2) * ·) hsig
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt hmu_pos), one_mul, mul_one, ← one_div] at h1
  exact h1

/-- Exact dynamical boost bounds `1 ≤ μ_{fR}(q²) < 4/3` for all `q² ≥ 0`. -/
theorem fR_mu_bounds {q2 : F} (hq : 0 ≤ q2) :
    1 ≤ mu_fR q2 ∧ mu_fR q2 < (4 : F) / (3 : F) := by
  have h3 : (0 : F) < 3 := ofNat_pos (by decide)
  have hden : 0 < 1 + q2 := add_pos_of_pos_of_nonneg zero_lt_one hq
  have h13 : (1 : F) < (4 : F) / (3 : F) := by
    have h4 : (3 : F) < (4 : F) := by
      rw [show (4 : F) = (3 : F) + 1 from ofNat_add_one 3]
      have h := add_lt_add_left (3 : F) zero_lt_one; rwa [add_zero] at h
    have h := mul_lt_mul_of_pos_right h4 (inv_pos h3)
    rwa [mul_inv_cancel (ne_of_gt h3), ← div_eq_mul_inv] at h
  unfold mu_fR
  refine ⟨?_, ?_⟩
  · rw [le_div_iff hden, one_mul]
    have hqle : q2 ≤ ((4 : F) / (3 : F)) * q2 := by
      have h := mul_le_mul_of_nonneg_right (le_of_lt h13) hq
      rwa [one_mul] at h
    exact add_le_add_left 1 hqle
  · have hlt : 1 + ((4 : F) / (3 : F)) * q2 < ((4 : F) / (3 : F)) * (1 + q2) := by
      rw [left_distrib, mul_one]
      exact add_lt_add_right (((4 : F) / (3 : F)) * q2) h13
    have hmul := mul_lt_mul_of_pos_right hlt (inv_pos hden)
    rw [mul_assoc, mul_inv_cancel (ne_of_gt hden), mul_one, ← div_eq_mul_inv] at hmul
    exact hmul

/-- Exact gravitational slip bounds `1/2 < η_{fR}(q²) ≤ 1` for all `q² ≥ 0`. -/
theorem fR_eta_bounds {q2 : F} (hq : 0 ≤ q2) :
    (1 : F) / (2 : F) < eta_fR q2 ∧ eta_fR q2 ≤ 1 := by
  have h3 : (0 : F) < 3 := ofNat_pos (by decide)
  have h43 : (0 : F) < (4 : F) / (3 : F) := div_pos (ofNat_pos (by decide)) h3
  have hden : 0 < 1 + ((4 : F) / (3 : F)) * q2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (le_of_lt h43) hq)
  have h24 : (2 : F) / (3 : F) ≤ (4 : F) / (3 : F) := by
    have h2lt4 : (2 : F) ≤ (4 : F) := by
      rw [show (4 : F) = (2 : F) * (2 : F) from ofNat_mul 2 2,
          two_eq_one_add_one, right_distrib, one_mul]
      have h := add_le_add_left (2 : F) (le_of_lt zero_lt_two); rwa [add_zero] at h
    exact div_le_div_of_nonneg_right h2lt4 (le_of_lt h3)
  have hhalf_43 : ((1 : F) / (2 : F)) * ((4 : F) / (3 : F)) = (2 : F) / (3 : F) := by
    rw [show (4 : F) = (2 : F) * (2 : F) from ofNat_mul 2 2, div_eq_mul_inv, div_eq_mul_inv,
        div_eq_mul_inv, one_mul]
    calc Field.inv (2 : F) * ((2 : F) * (2 : F) * Field.inv (3 : F))
        = (Field.inv (2 : F) * (2 : F)) * ((2 : F) * Field.inv (3 : F)) := by ac_rfl
      _ = (2 : F) * Field.inv (3 : F) := by rw [inv_mul_cancel two_ne_zero, one_mul]
  unfold eta_fR
  refine ⟨?_, ?_⟩
  · have hhalf_lt1 : (1 : F) / (2 : F) < 1 := by
      have h := mul_lt_mul_of_pos_right (show (1 : F) < (2 : F) by
        rw [two_eq_one_add_one]; have h1 := add_lt_add_left (1 : F) zero_lt_one; rwa [add_zero] at h1)
        (inv_pos zero_lt_two)
      rwa [one_mul, mul_inv_cancel two_ne_zero, ← one_div] at h
    have hlt : ((1 : F) / (2 : F)) * (1 + ((4 : F) / (3 : F)) * q2) < 1 + ((2 : F) / (3 : F)) * q2 := by
      rw [left_distrib, mul_one, ← mul_assoc, hhalf_43]
      exact add_lt_add_right (((2 : F) / (3 : F)) * q2) hhalf_lt1
    have hmul := mul_lt_mul_of_pos_right hlt (inv_pos hden)
    rw [mul_assoc, mul_inv_cancel (ne_of_gt hden), mul_one, ← div_eq_mul_inv] at hmul
    exact hmul
  · rw [div_le_iff hden, one_mul]
    exact add_le_add_left 1 (mul_le_mul_of_nonneg_right h24 hq)

end Wave6Theorems

end QuantumGR
