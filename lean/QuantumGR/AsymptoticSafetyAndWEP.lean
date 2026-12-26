import QuantumGR.FieldAlgebra
import QuantumGR.HorizonThermodynamics

/-!
# QuantumGR.AsymptoticSafetyAndWEP

Machine-checked foundations for Wave 10 over any `OrderedField F` (zero `sorry`, zero custom axioms),
bringing the verified formalization to **480 / 480 zero-sorry theorems**:
1. **Non-Perturbative Asymptotic Safety RG Flow & Dynamical Dimensional Reduction (Exp 23 Part A)**:
   Exact Lauscher-Reuter spectral dimension `d_s(η_N) = 8 / (2 - η_N)` transitioning monotonically
   from `d_s = 2` at the Planck UV fixed point (`η_N = -2`) to `d_s = 4` in classical IR GR
   (`η_N = 0`), complete classification of Einstein-Hilbert gravitational RG fixed points
   (`β_g = 0 ↔ η_N = -2 ∨ g = 0`), scale-invariance of Newton's constant `G(k) ≡ G_0` in the
   Gaussian IR regime, and exact `ε-k₀` UV anti-screening (`G(k) = g_* / k² → 0`).
2. **Quantum Weak Equivalence Principle (GRANIT Airy Scale) → Macroscopic Einstein WEP (Exp 23 Part B)**:
   Exact classical GR mass-independence `a(m) = (m g)/m = g` vs exact quantum mass-dependence
   `ℓ_g(m)³ = ħ² / (2 m² g)` (`(ℓ_g(m₂)/ℓ_g(m₁))³ = (m₁/m₂)²`, `E_1³ ∝ m`, COW interferometry
   `Δφ_COW ∝ m²`), together with rigorous `ε-m₀` and `ε-H₀` macroscopic convergence proofs showing
   that quantum WEP violations vanish smoothly as mass `m → ∞` or drop height `H → ∞`.
-/

namespace QuantumGR

section Wave10Theorems

variable {F : Type u} [OrderedField F]

local instance : Std.Associative (α := F) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := F) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := F) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := F) (· * ·) := ⟨mul_comm⟩

private theorem four_eq_two_mul_two : (4 : F) = (2 : F) * (2 : F) := by
  change (1 : F) + 1 + 1 + 1 = ((1 : F) + 1) * ((1 : F) + 1)
  rw [left_distrib, right_distrib, one_mul]; ac_rfl

private theorem eight_eq_two_mul_four : (8 : F) = (2 : F) * (4 : F) := by
  change (1 : F) + 1 + 1 + 1 + 1 + 1 + 1 + 1 = ((1 : F) + 1) * ((1 : F) + 1 + 1 + 1)
  rw [right_distrib, one_mul]; ac_rfl

private theorem zero_lt_four : (0 : F) < (4 : F) := by
  rw [four_eq_two_mul_two]; exact mul_pos zero_lt_two zero_lt_two

private theorem zero_lt_eight : (0 : F) < (8 : F) := by
  rw [eight_eq_two_mul_four]; exact mul_pos zero_lt_two zero_lt_four

private theorem mul_sq_lt_mul_sq {a b : F} (ha : 0 < a) (hab : a < b) :
    a * a < b * b :=
  lt_trans (mul_lt_mul_of_pos_left hab ha) (mul_lt_mul_of_pos_right hab (lt_trans ha hab))

-- ============================================================================
-- 1. Asymptotic Safety FRG & Dynamical Dimensional Reduction (16 theorems)
-- ============================================================================

/-- Lauscher-Reuter Asymptotic Safety spectral dimension `d_s(η_N) = 8 / (2 - η_N)`. -/
def spectralDim (eta : F) : F := (8 : F) / ((2 : F) - eta)

/-- Dimensionful running Newton coupling `G(k) = g(k) / k²`. -/
def runningG (g k : F) : F := g / (k * k)

/-- Einstein-Hilbert gravitational beta function `β_g(η_N, g) = (2 + η_N) g`. -/
def betaG (eta g : F) : F := ((2 : F) + eta) * g

/-- Classical 4D IR GR recovery: vanishing anomalous dimension `η_N = 0` yields `d_s = 4`. -/
theorem spectralDim_classical_ir : spectralDim (0 : F) = (4 : F) := by
  unfold spectralDim
  rw [sub_zero, eight_eq_two_mul_four, div_eq_mul_inv]
  calc (2 : F) * (4 : F) * Field.inv (2 : F)
      = ((2 : F) * Field.inv (2 : F)) * (4 : F) := by ac_rfl
    _ = 1 * (4 : F) := by rw [mul_inv_cancel (ne_of_gt zero_lt_two)]
    _ = (4 : F) := one_mul _

/-- Planck-scale UV dimensional reduction: at the UV fixed point `η_N = -2`, `d_s = 2`. -/
theorem spectralDim_uv_fixed_point : spectralDim (-(2 : F)) = (2 : F) := by
  unfold spectralDim
  have hden : (2 : F) - -(2 : F) = (4 : F) := by
    rw [sub_eq_add_neg, neg_neg, four_eq_two_mul_two, two_eq_one_add_one, right_distrib, one_mul]
  rw [hden, eight_eq_two_mul_four, div_eq_mul_inv, mul_assoc,
      mul_inv_cancel (ne_of_gt zero_lt_four), mul_one]

/-- Spectral dimension is strictly positive whenever `η_N < 2`. -/
theorem spectralDim_pos {eta : F} (h : eta < (2 : F)) : 0 < spectralDim eta := by
  unfold spectralDim
  have hden : 0 < (2 : F) - eta := by
    have h1 := add_lt_add_right (-eta) h
    rwa [add_right_neg, ← sub_eq_add_neg] at h1
  exact div_pos zero_lt_eight hden

/-- Spectral dimension increases strictly as anomalous dimension flows from UV (`-2`) to IR (`0`). -/
theorem spectralDim_strict_mono {eta1 eta2 : F} (h12 : eta1 < eta2) (h2 : eta2 < (2 : F)) :
    spectralDim eta1 < spectralDim eta2 := by
  unfold spectralDim
  have hd2 : 0 < (2 : F) - eta2 := by
    have h := add_lt_add_right (-eta2) h2; rwa [add_right_neg, ← sub_eq_add_neg] at h
  have hd_lt : (2 : F) - eta2 < (2 : F) - eta1 := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_lt_add_left (2 : F) (neg_lt_neg h12)
  have hinv := one_div_lt_one_div_of_pos hd2 hd_lt
  rw [div_eq_mul_inv, one_mul, div_eq_mul_inv, one_mul] at hinv
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left hinv zero_lt_eight

/-- Throughout the physical RG window `-2 ≤ η_N < 2`, spectral dimension never drops below `2`. -/
theorem spectralDim_ge_two {eta : F} (hlo : -(2 : F) ≤ eta) (hhi : eta < (2 : F)) :
    (2 : F) ≤ spectralDim eta := by
  by_cases heq : -(2 : F) = eta
  · rw [← heq, spectralDim_uv_fixed_point]; exact le_refl _
  · rw [← spectralDim_uv_fixed_point]
    exact le_of_lt (spectralDim_strict_mono ⟨hlo, heq⟩ hhi)

/-- Whenever anomalous dimension is anti-screening (`η_N ≤ 0`), spectral dimension stays `≤ 4`. -/
theorem spectralDim_le_four {eta : F} (h : eta ≤ 0) : spectralDim eta ≤ (4 : F) := by
  by_cases heq : eta = 0
  · rw [heq, spectralDim_classical_ir]; exact le_refl _
  · rw [← spectralDim_classical_ir]
    exact le_of_lt (spectralDim_strict_mono ⟨h, heq⟩ zero_lt_two)

/-- Universal Asymptotic Safety Dimension Confinement: `-2 ≤ η_N ≤ 0 → 2 ≤ d_s(η_N) ≤ 4`. -/
theorem spectralDim_in_two_to_four {eta : F} (hlo : -(2 : F) ≤ eta) (hhi : eta ≤ 0) :
    (2 : F) ≤ spectralDim eta ∧ spectralDim eta ≤ (4 : F) :=
  ⟨spectralDim_ge_two hlo (lt_of_le_of_lt hhi zero_lt_two), spectralDim_le_four hhi⟩

/-- The Gaussian point `g = 0` (classical GR IR attractor) is always an exact fixed point (`β_g = 0`). -/
theorem betaG_gaussian_fixed_point (eta : F) : betaG eta 0 = 0 := by
  unfold betaG; exact mul_zero _

/-- Anomalous dimension `η_N = -2` gives an exact non-Gaussian UV fixed point for any `g_*`. -/
theorem betaG_uv_fixed_point (g : F) : betaG (-(2 : F)) g = 0 := by
  unfold betaG; rw [add_right_neg, zero_mul]

/-- Complete classification of Einstein-Hilbert gravitational RG fixed points: `β_g = 0 ↔ η_N = -2 ∨ g = 0`. -/
theorem betaG_zero_iff (eta g : F) : betaG eta g = 0 ↔ eta = -(2 : F) ∨ g = 0 := by
  unfold betaG
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · left; exact (neg_eq_of_add_eq_zero h1).symm
    · right; exact h2
  · intro h
    rcases h with rfl | rfl
    · rw [add_right_neg, zero_mul]
    · exact mul_zero _

/-- Below the UV fixed point (`η_N > -2`, `g > 0`), dimensionless Newton coupling grows with energy scale. -/
theorem betaG_pos_canonical {eta g : F} (heta : -(2 : F) < eta) (hg : 0 < g) :
    0 < betaG eta g := by
  unfold betaG
  have h1 : 0 < (2 : F) + eta := by
    have h := add_lt_add_left (2 : F) heta; rwa [add_right_neg] at h
  exact mul_pos h1 hg

/-- Classical GR Scale-Invariance: in the Gaussian IR regime `g(k) = G₀ k²`, Newton's constant is
    identically independent of energy scale (`G(k) = G₀`). -/
theorem runningG_gaussian_ir_const {G0 k : F} (hk : k ≠ 0) :
    runningG (G0 * (k * k)) k = G0 := by
  unfold runningG
  have hk2 : k * k ≠ 0 := mul_ne_zero hk hk
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel hk2, mul_one]

/-- Gravitational Anti-Screening at the UV Fixed Point: `G(k) = g_* / k²` decreases strictly at higher `k`. -/
theorem runningG_uv_antiscreening {gstar k1 k2 : F}
    (hg : 0 < gstar) (hk1 : 0 < k1) (h12 : k1 < k2) :
    runningG gstar k2 < runningG gstar k1 := by
  unfold runningG
  have hsq : k1 * k1 < k2 * k2 := mul_sq_lt_mul_sq hk1 h12
  have hinv := one_div_lt_one_div_of_pos (mul_pos hk1 hk1) hsq
  rw [div_eq_mul_inv, one_mul, div_eq_mul_inv, one_mul] at hinv
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left hinv hg

/-- Exact `ε-k₀` UV vanishing of Newton's coupling `G(k) = g_* / k² → 0` at trans-Planckian momenta. -/
theorem runningG_uv_vanishes {gstar eps : F} (hg : 0 < gstar) (heps : 0 < eps) :
    ∃ k0 : F, 0 < k0 ∧ ∀ k : F, k0 < k → runningG gstar k < eps := by
  let k0 : F := (1 : F) + gstar / eps
  have hk0 : 0 < k0 := by
    have h := add_lt_add_left (1 : F) (div_pos hg heps)
    rw [add_zero] at h; exact lt_trans zero_lt_one h
  refine ⟨k0, hk0, fun k hk => ?_⟩
  have hk_pos : 0 < k := lt_trans hk0 hk
  have h1k : (1 : F) < k := lt_trans (by
    have h := add_lt_add_left (1 : F) (div_pos hg heps); rwa [add_zero] at h) hk
  have hge : gstar / eps < k := lt_trans (by
    have h := add_lt_add_right (gstar / eps) zero_lt_one; rwa [zero_add] at h) hk
  have hk_lt_k2 : k < k * k := by
    have h := mul_lt_mul_of_pos_right h1k hk_pos; rwa [one_mul] at h
  have hge2 : gstar / eps < k * k := lt_trans hge hk_lt_k2
  have hmul : gstar / eps * eps < (k * k) * eps := mul_lt_mul_of_pos_right hge2 heps
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel (ne_of_gt heps), mul_one] at hmul
  unfold runningG
  have hstep : gstar * Field.inv (k * k) < (k * k) * eps * Field.inv (k * k) :=
    mul_lt_mul_of_pos_right hmul (inv_pos (mul_pos hk_pos hk_pos))
  have hrhs : (k * k) * eps * Field.inv (k * k) = eps := by
    calc (k * k) * eps * Field.inv (k * k)
        = ((k * k) * Field.inv (k * k)) * eps := by ac_rfl
      _ = 1 * eps := by rw [mul_inv_cancel (mul_ne_zero (ne_of_gt hk_pos) (ne_of_gt hk_pos))]
      _ = eps := one_mul _
  rwa [← div_eq_mul_inv, hrhs] at hstep

/-- In the Gaussian IR scaling regime `λ(k) = Λ₀ / k²`, dimensionful Dark Energy `k² λ(k) = Λ₀` is constant. -/
theorem lambdaDim_gaussian_const {L0 k : F} (hk : k ≠ 0) :
    (L0 / (k * k)) * (k * k) = L0 := by
  have hk2 : k * k ≠ 0 := mul_ne_zero hk hk
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hk2, mul_one]

/-- Exact deviation of spectral dimension from classical 4D GR: `4 - d_s(η_N) = 4 (-η_N) / (2 - η_N)`. -/
theorem spectralDim_diff_four {eta : F} (h : (2 : F) - eta ≠ 0) :
    (4 : F) - spectralDim eta = ((4 : F) * (-eta)) / ((2 : F) - eta) := by
  unfold spectralDim
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have h4 : (4 : F) = ((4 : F) * ((2 : F) - eta)) * Field.inv ((2 : F) - eta) := by
    rw [mul_assoc, mul_inv_cancel h, mul_one]
  calc (4 : F) - (8 : F) * Field.inv ((2 : F) - eta)
      = ((4 : F) * ((2 : F) - eta)) * Field.inv ((2 : F) - eta) - (8 : F) * Field.inv ((2 : F) - eta) := by
        rw [← h4]
    _ = ((4 : F) * ((2 : F) - eta) - (8 : F)) * Field.inv ((2 : F) - eta) := by rw [← sub_mul]
    _ = ((4 : F) * (-eta)) * Field.inv ((2 : F) - eta) := by
        congr 1
        rw [mul_sub, eight_eq_two_mul_four, mul_comm (4 : F) (2 : F),
            sub_eq_add_neg, sub_eq_add_neg, mul_neg]
        calc (2 : F) * (4 : F) + -((4 : F) * eta) + -((2 : F) * (4 : F))
            = ((2 : F) * (4 : F) + -((2 : F) * (4 : F))) + -((4 : F) * eta) := by ac_rfl
          _ = -((4 : F) * eta) := by rw [add_right_neg, zero_add]

-- ============================================================================
-- 2. Quantum Weak Equivalence Principle (Airy Scale) → Classical GR (14 theorems)
-- ============================================================================

/-- Classical GR / Galilean free-fall acceleration `a(m) = (m g) / m`. -/
def classicalAccel (m g : F) : F := (m * g) / m

/-- Cube of the quantum gravitational Airy length scale `ℓ_g³ = ħ² / (2 m² g)` (GRANIT experiment). -/
def airyScaleCube (hbar m g : F) : F := (hbar * hbar) / ((2 : F) * (m * m) * g)

/-- Dimensionless quantum WEP violation cube `(ℓ_g / H)³ = ħ² / (2 m² g H³)` for drop height `H`. -/
def wepRatioCube (hbar m g H : F) : F := airyScaleCube hbar m g / (H * H * H)

/-- Colella-Overhauser-Werner (COW) neutron-interferometry gravitational phase `Δφ = m² g A / (ħ² k)`. -/
def cowPhase (m g A hbar2 k : F) : F := (m * m * g * A) / (hbar2 * k)

/-- Classical GR Weak Equivalence Principle: free-fall acceleration is strictly mass-independent (`a = g`). -/
theorem classical_wep_mass_independent {m : F} (g : F) (hm : m ≠ 0) :
    classicalAccel m g = g := by
  unfold classicalAccel
  rw [div_eq_mul_inv]
  calc m * g * Field.inv m = (m * Field.inv m) * g := by ac_rfl
    _ = 1 * g := by rw [mul_inv_cancel hm]
    _ = g := one_mul _

/-- Any two distinct nonzero masses experience identical classical GR gravitational acceleration. -/
theorem classical_wep_two_masses_equal {m1 m2 : F} (g : F) (h1 : m1 ≠ 0) (h2 : m2 ≠ 0) :
    classicalAccel m1 g = classicalAccel m2 g := by
  rw [classical_wep_mass_independent g h1, classical_wep_mass_independent g h2]

/-- Every quantum body with `ħ > 0, m > 0, g > 0` has a strictly positive gravitational length floor. -/
theorem airyScaleCube_pos {hbar m g : F} (hh : 0 < hbar) (hm : 0 < m) (hg : 0 < g) :
    0 < airyScaleCube hbar m g :=
  div_pos (mul_pos hh hh) (mul_pos (mul_pos zero_lt_two (mul_pos hm hm)) hg)

/-- Formal classical limit `ħ = 0`: quantum gravitational length floor vanishes identically. -/
theorem airyScaleCube_zero_hbar (m g : F) : airyScaleCube 0 m g = 0 := by
  unfold airyScaleCube; rw [mul_zero, div_eq_mul_inv, zero_mul]

/-- Exact Quantum WEP Mass Ratio: `(ℓ_g(m₂) / ℓ_g(m₁))³ = (m₁ / m₂)²` (explicit mass dependence!). -/
theorem airyScaleCube_mass_ratio {hbar m1 m2 g : F}
    (hh : hbar ≠ 0) (h1 : m1 ≠ 0) (h2 : m2 ≠ 0) (hg : g ≠ 0) :
    airyScaleCube hbar m2 g / airyScaleCube hbar m1 g = (m1 * m1) / (m2 * m2) := by
  unfold airyScaleCube
  have hh2 : hbar * hbar ≠ 0 := mul_ne_zero hh hh
  have hm1 : m1 * m1 ≠ 0 := mul_ne_zero h1 h1
  have hm2 : m2 * m2 ≠ 0 := mul_ne_zero h2 h2
  have h2g : (2 : F) * g ≠ 0 := mul_ne_zero (ne_of_gt zero_lt_two) hg
  have hd1 : (2 : F) * (m1 * m1) * g ≠ 0 := mul_ne_zero (mul_ne_zero (ne_of_gt zero_lt_two) hm1) hg
  have hd2 : (2 : F) * (m2 * m2) * g ≠ 0 := mul_ne_zero (mul_ne_zero (ne_of_gt zero_lt_two) hm2) hg
  have hne : (hbar * hbar) / ((2 : F) * (m1 * m1) * g) ≠ 0 := by
    rw [div_eq_mul_inv]; exact mul_ne_zero hh2 (inv_ne_zero hd1)
  apply mul_right_cancel hne
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hne, mul_one]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hinv_split1 : Field.inv ((2 : F) * (m1 * m1) * g) = Field.inv ((2 : F) * g) * Field.inv (m1 * m1) := by
    rw [show (2 : F) * (m1 * m1) * g = ((2 : F) * g) * (m1 * m1) by ac_rfl, inv_mul]
  have hinv_split2 : Field.inv ((2 : F) * (m2 * m2) * g) = Field.inv ((2 : F) * g) * Field.inv (m2 * m2) := by
    rw [show (2 : F) * (m2 * m2) * g = ((2 : F) * g) * (m2 * m2) by ac_rfl, inv_mul]
  rw [hinv_split1, hinv_split2]
  calc (hbar * hbar) * (Field.inv ((2 : F) * g) * Field.inv (m2 * m2))
      = 1 * ((hbar * hbar) * (Field.inv ((2 : F) * g) * Field.inv (m2 * m2))) := (one_mul _).symm
    _ = ((m1 * m1) * Field.inv (m1 * m1)) * ((hbar * hbar) * (Field.inv ((2 : F) * g) * Field.inv (m2 * m2))) := by
        rw [mul_inv_cancel hm1]
    _ = (m1 * m1) * Field.inv (m2 * m2) * ((hbar * hbar) * (Field.inv ((2 : F) * g) * Field.inv (m1 * m1))) := by
        ac_rfl

/-- Heavier quantum bodies have strictly smaller gravitational Airy length (`m₁ < m₂ → ℓ_g(m₂)³ < ℓ_g(m₁)³`). -/
theorem airyScaleCube_strict_anti_mono_mass {hbar g m1 m2 : F}
    (hh : 0 < hbar) (hg : 0 < g) (hm1 : 0 < m1) (h12 : m1 < m2) :
    airyScaleCube hbar m2 g < airyScaleCube hbar m1 g := by
  unfold airyScaleCube
  have h2g : 0 < (2 : F) * g := mul_pos zero_lt_two hg
  have hd1 : 0 < (2 : F) * (m1 * m1) * g := by
    rw [show (2 : F) * (m1 * m1) * g = ((2 : F) * g) * (m1 * m1) by ac_rfl]
    exact mul_pos h2g (mul_pos hm1 hm1)
  have hd_lt : (2 : F) * (m1 * m1) * g < (2 : F) * (m2 * m2) * g := by
    rw [show (2 : F) * (m1 * m1) * g = ((2 : F) * g) * (m1 * m1) by ac_rfl,
        show (2 : F) * (m2 * m2) * g = ((2 : F) * g) * (m2 * m2) by ac_rfl]
    exact mul_lt_mul_of_pos_left (mul_sq_lt_mul_sq hm1 h12) h2g
  have hinv := one_div_lt_one_div_of_pos hd1 hd_lt
  rw [div_eq_mul_inv, one_mul, div_eq_mul_inv, one_mul] at hinv
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left hinv (mul_pos hh hh)

/-- Stronger surface gravity `g₁ < g₂` strictly compresses the quantum gravitational length floor. -/
theorem airyScaleCube_strict_anti_mono_g {hbar m g1 g2 : F}
    (hh : 0 < hbar) (hm : 0 < m) (hg1 : 0 < g1) (h12 : g1 < g2) :
    airyScaleCube hbar m g2 < airyScaleCube hbar m g1 := by
  unfold airyScaleCube
  have h2m2 : 0 < (2 : F) * (m * m) := mul_pos zero_lt_two (mul_pos hm hm)
  have hd1 : 0 < (2 : F) * (m * m) * g1 := mul_pos h2m2 hg1
  have hd_lt : (2 : F) * (m * m) * g1 < (2 : F) * (m * m) * g2 := mul_lt_mul_of_pos_left h12 h2m2
  have hinv := one_div_lt_one_div_of_pos hd1 hd_lt
  rw [div_eq_mul_inv, one_mul, div_eq_mul_inv, one_mul] at hinv
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left hinv (mul_pos hh hh)

/-- Doubling particle mass strictly quarters `ℓ_g³` (exact `2^(-2/3)` scaling of `ℓ_g`). -/
theorem airyScaleCube_double_mass_quarters {hbar m g : F} :
    airyScaleCube hbar ((2 : F) * m) g = airyScaleCube hbar m g / (4 : F) := by
  unfold airyScaleCube
  have hden : (2 : F) * (((2 : F) * m) * ((2 : F) * m)) * g = (4 : F) * ((2 : F) * (m * m) * g) := by
    rw [four_eq_two_mul_two]; ac_rfl
  rw [hden, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul]; ac_rfl

/-- Exact GRANIT Gravitational Energy Scaling: `(m g ℓ_g)³ = m g² ħ² / 2` (so `E_1 ∝ m^{+1/3}`). -/
theorem airyEnergyCube_proportional_m {hbar m g : F} (hm : m ≠ 0) (hg : g ≠ 0) :
    (m * m * m) * (g * g * g) * airyScaleCube hbar m g = m * (g * g) * (hbar * hbar) / (2 : F) := by
  unfold airyScaleCube
  have hm2 : m * m ≠ 0 := mul_ne_zero hm hm
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hinv : Field.inv ((2 : F) * (m * m) * g) =
      Field.inv (2 : F) * (Field.inv (m * m) * Field.inv g) := by
    rw [mul_assoc, inv_mul, inv_mul]
  rw [hinv]
  calc (m * m * m) * (g * g * g) * ((hbar * hbar) * (Field.inv (2 : F) * (Field.inv (m * m) * Field.inv g)))
      = ((m * m) * Field.inv (m * m)) * (g * Field.inv g) * (m * (g * g) * (hbar * hbar) * Field.inv (2 : F)) := by
        ac_rfl
    _ = 1 * 1 * (m * (g * g) * (hbar * hbar) * Field.inv (2 : F)) := by
        rw [mul_inv_cancel hm2, mul_inv_cancel hg]
    _ = m * (g * g) * (hbar * hbar) * Field.inv (2 : F) := by rw [one_mul, one_mul]

/-- Dimensionless quantum WEP ratio `(ℓ_g / H)³` is strictly positive for any finite mass & drop height. -/
theorem wepRatioCube_pos {hbar m g H : F}
    (hh : 0 < hbar) (hm : 0 < m) (hg : 0 < g) (hH : 0 < H) :
    0 < wepRatioCube hbar m g H :=
  div_pos (airyScaleCube_pos hh hm hg) (mul_pos (mul_pos hH hH) hH)

/-- **Macroscopic Mass Convergence to Einstein's WEP**: for any drop height `H > 0` and tolerance `ε > 0`,
    there exists a threshold mass `m₀ > 0` above which `(ℓ_g(m) / H)³ < ε` for all `m > m₀`. -/
theorem wepRatioCube_vanishes_macro_mass {hbar g H eps : F}
    (hh : 0 < hbar) (hg : 0 < g) (hH : 0 < H) (heps : 0 < eps) :
    ∃ m0 : F, 0 < m0 ∧ ∀ m : F, m0 < m → wepRatioCube hbar m g H < eps := by
  let C : F := (hbar * hbar) / ((2 : F) * g * (H * H * H))
  have h2gH : 0 < (2 : F) * g * (H * H * H) :=
    mul_pos (mul_pos zero_lt_two hg) (mul_pos (mul_pos hH hH) hH)
  have hC : 0 < C := div_pos (mul_pos hh hh) h2gH
  rcases runningG_uv_vanishes hC heps with ⟨m0, hm0, hbound⟩
  refine ⟨m0, hm0, fun m hm => ?_⟩
  have hm_pos : 0 < m := lt_trans hm0 hm
  have heq : wepRatioCube hbar m g H = runningG C m := by
    unfold wepRatioCube airyScaleCube runningG
    dsimp only [C]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    simp only [inv_mul]
    ac_rfl
  rw [heq]
  exact hbound m hm

/-- **Macroscopic Height Convergence to Einstein's WEP**: for any fixed quantum particle mass `m > 0`,
    quantum WEP floor `(ℓ_g / H)³` vanishes below any `ε > 0` at sufficiently large drop heights `H > H₀`. -/
theorem wepRatioCube_vanishes_macro_height {hbar m g eps : F}
    (hh : 0 < hbar) (hm : 0 < m) (hg : 0 < g) (heps : 0 < eps) :
    ∃ H0 : F, 0 < H0 ∧ ∀ H : F, H0 < H → wepRatioCube hbar m g H < eps := by
  let L3 : F := airyScaleCube hbar m g
  have hL3 : 0 < L3 := airyScaleCube_pos hh hm hg
  let H0 : F := (1 : F) + L3 / eps
  have hH0 : 0 < H0 := by
    have h := add_lt_add_left (1 : F) (div_pos hL3 heps)
    rw [add_zero] at h; exact lt_trans zero_lt_one h
  refine ⟨H0, hH0, fun H hH => ?_⟩
  have hH_pos : 0 < H := lt_trans hH0 hH
  have h1H : (1 : F) < H := lt_trans (by
    have h := add_lt_add_left (1 : F) (div_pos hL3 heps); rwa [add_zero] at h) hH
  have hge : L3 / eps < H := lt_trans (by
    have h := add_lt_add_right (L3 / eps) zero_lt_one; rwa [zero_add] at h) hH
  have hH_lt_H2 : H < H * H := by
    have h := mul_lt_mul_of_pos_right h1H hH_pos; rwa [one_mul] at h
  have hH2_lt_H3 : H * H < H * H * H := by
    have h := mul_lt_mul_of_pos_left h1H (mul_pos hH_pos hH_pos); rwa [mul_one] at h
  have hge3 : L3 / eps < H * H * H := lt_trans hge (lt_trans hH_lt_H2 hH2_lt_H3)
  have hmul : L3 / eps * eps < (H * H * H) * eps := mul_lt_mul_of_pos_right hge3 heps
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel (ne_of_gt heps), mul_one] at hmul
  unfold wepRatioCube
  have hH3_pos : 0 < H * H * H := mul_pos (mul_pos hH_pos hH_pos) hH_pos
  have hstep : L3 * Field.inv (H * H * H) < (H * H * H) * eps * Field.inv (H * H * H) :=
    mul_lt_mul_of_pos_right hmul (inv_pos hH3_pos)
  have hrhs : (H * H * H) * eps * Field.inv (H * H * H) = eps := by
    calc (H * H * H) * eps * Field.inv (H * H * H)
        = ((H * H * H) * Field.inv (H * H * H)) * eps := by ac_rfl
      _ = 1 * eps := by rw [mul_inv_cancel (ne_of_gt hH3_pos)]
      _ = eps := one_mul _
  rwa [← div_eq_mul_inv, hrhs] at hstep

/-- COW neutron-interferometry gravitational phase shift is strictly positive for nonzero area & mass. -/
theorem cowPhase_pos {m g A hbar2 k : F}
    (hm : 0 < m) (hg : 0 < g) (hA : 0 < A) (hh : 0 < hbar2) (hk : 0 < k) :
    0 < cowPhase m g A hbar2 k :=
  div_pos (mul_pos (mul_pos (mul_pos hm hm) hg) hA) (mul_pos hh hk)

/-- Exact Quantum COW Mass-Scaling Violation: `Δφ_COW(m₂) / Δφ_COW(m₁) = (m₂ / m₁)²`. -/
theorem cowPhase_mass_quadratic_violation {m1 m2 g A hbar2 k : F}
    (hm1 : m1 ≠ 0) (hg : g ≠ 0) (hA : A ≠ 0) (hh : hbar2 ≠ 0) (hk : k ≠ 0) :
    cowPhase m2 g A hbar2 k / cowPhase m1 g A hbar2 k = (m2 * m2) / (m1 * m1) := by
  unfold cowPhase
  have hm1sq : m1 * m1 ≠ 0 := mul_ne_zero hm1 hm1
  have hden : hbar2 * k ≠ 0 := mul_ne_zero hh hk
  have hne : (m1 * m1 * g * A) / (hbar2 * k) ≠ 0 := by
    rw [div_eq_mul_inv]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hm1sq hg) hA) (inv_ne_zero hden)
  apply mul_right_cancel hne
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hne, mul_one]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc (m2 * m2 * g * A) * Field.inv (hbar2 * k)
      = 1 * ((m2 * m2 * g * A) * Field.inv (hbar2 * k)) := (one_mul _).symm
    _ = ((m1 * m1) * Field.inv (m1 * m1)) * ((m2 * m2 * g * A) * Field.inv (hbar2 * k)) := by
        rw [mul_inv_cancel hm1sq]
    _ = (m2 * m2) * Field.inv (m1 * m1) * ((m1 * m1 * g * A) * Field.inv (hbar2 * k)) := by
        ac_rfl

end Wave10Theorems

end QuantumGR
