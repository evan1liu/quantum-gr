import QuantumGR.FieldAlgebra
import QuantumGR.DiscreteReggeGaussBonnet
import QuantumGR.DecoherencePointerBounds

/-!
# QuantumGR.HolographicAndADM

Formal verification across ADM binding energy, BTZ holography, and lattice graviton IR dispersion:
ADM Lichnerowicz negative binding energy (`M_ADM < M_bare`, quantitative `δ`-bound), BTZ/Cardy/
entanglement first-law identities, and 4th-order lattice graviton dispersion anisotropy (`[1,0,0]`
`k²/12`, `[1,1,0]` `k²/24`, `[1,1,1]` `k²/36`, gap `k²/18`, global 3D cubic envelope).
-/

namespace QuantumGR

section HolographicAndADM

variable {F : Type u} [OrderedField F]

local instance : Std.Associative (α := F) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := F) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := F) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := F) (· * ·) := ⟨mul_comm⟩

/-! ## Part 1: ADM Lichnerowicz Nonlinear Negative Binding Energy -/

theorem fpow_pos {x : F} (hx : 0 < x) (k : Nat) : 0 < fpow x k := by
  induction k with | zero => exact zero_lt_one | succ _ ih => exact mul_pos ih hx

theorem finSum_pos_of_pos {n : Nat} (hn : 0 < n) {f : Fin n → F} (hf : ∀ i, 0 < f i) : 0 < finSum f := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m => rw [finSum_succ]; exact add_pos_of_nonneg_of_pos (finSum_nonneg fun i => le_of_lt (hf i.castSucc)) (hf (Fin.last m))

/-- Discrete ADM mass functional `M_ADM = ∑ ρᵢ ψᵢ⁵`. -/
def M_ADM {n : Nat} (rho psi : Fin n → F) : F := finSum (fun i => rho i * fpow (psi i) 5)
/-- Discrete bare proper mass functional `M_bare = ∑ ρᵢ ψᵢ⁶`. -/
def M_bare {n : Nat} (rho psi : Fin n → F) : F := finSum (fun i => rho i * fpow (psi i) 6)

theorem M_ADM_pos {n : Nat} (hn : 0 < n) (rho psi : Fin n → F)
    (hrho : ∀ i, 0 < rho i) (hpsi : ∀ i, 0 < psi i) : 0 < M_ADM rho psi :=
  finSum_pos_of_pos hn (fun i => mul_pos (hrho i) (fpow_pos (hpsi i) 5))

/-- Exact difference identity: `M_bare - M_ADM = ∑ ρᵢ ψᵢ⁵ (ψᵢ - 1)`. -/
theorem M_bare_sub_M_ADM_eq {n : Nat} (rho psi : Fin n → F) :
    M_bare rho psi - M_ADM rho psi = finSum (fun i => rho i * fpow (psi i) 5 * (psi i - 1)) := by
  unfold M_bare M_ADM; rw [← finSum_sub]
  apply finSum_congr; intro i; rw [fpow_succ, ← mul_assoc, mul_sub, mul_one]

/-- Nonlinear ADM Lichnerowicz Negative Binding Energy: `M_ADM < M_bare` (`M_ADM - M_bare < 0`). -/
theorem adm_lichnerowicz_binding_energy_negative {n : Nat} (hn : 0 < n)
    (rho psi : Fin n → F) (hrho : ∀ i, 0 < rho i) (hpsi : ∀ i, (1 : F) < psi i) :
    M_ADM rho psi < M_bare rho psi ∧ M_ADM rho psi - M_bare rho psi < 0 := by
  have hdiff : 0 < M_bare rho psi - M_ADM rho psi := by
    rw [M_bare_sub_M_ADM_eq]
    exact finSum_pos_of_pos hn (fun i =>
      mul_pos (mul_pos (hrho i) (fpow_pos (lt_trans zero_lt_one (hpsi i)) 5)) (sub_pos.mpr (hpsi i)))
  have hneg : M_ADM rho psi - M_bare rho psi < 0 := by
    have h := neg_lt_neg hdiff; rw [neg_sub, neg_zero] at h; exact h
  exact ⟨sub_pos.mp hdiff, hneg⟩

/-- Quantitative binding-energy bound: `ψᵢ ≥ 1 + δ` (`δ > 0`) implies `M_bare - M_ADM ≥ δ · M_ADM`. -/
theorem adm_lichnerowicz_binding_quantitative_bound {n : Nat} (rho psi : Fin n → F) (delta : F)
    (hrho : ∀ i, 0 < rho i) (hdelta : 0 < delta) (hpsi : ∀ i, (1 : F) + delta ≤ psi i) :
    delta * M_ADM rho psi ≤ M_bare rho psi - M_ADM rho psi := by
  rw [M_bare_sub_M_ADM_eq]; unfold M_ADM; rw [← finSum_mul_left]
  apply finSum_le_finSum; intro i
  have hcoef := le_of_lt (mul_pos (hrho i) (fpow_pos (lt_of_lt_of_le (add_pos zero_lt_one hdelta) (hpsi i)) 5))
  have hstep : delta ≤ psi i - 1 := by
    have h := add_le_add_right (-(1 : F)) (hpsi i)
    rw [add_comm (1 : F) delta, ← sub_eq_add_neg, add_sub_cancel, ← sub_eq_add_neg] at h; exact h
  rw [mul_comm delta]; exact mul_le_mul_of_nonneg_left hstep hcoef

/-! ## Part 2: Holographic BTZ / Cardy / Entanglement First Law -/

/-- BTZ horizon entropy density `s_BH = π c / (3 β)`. -/
def s_BH_BTZ (pi c beta : F) : F := pi * c / ((3 : F) * beta)
/-- 2D CFT thermal energy density `T₀₀ = π c / (6 β²)`. -/
def T00_CFT (pi c beta : F) : F := pi * c / ((6 : F) * (beta * beta))
/-- Entanglement first-law quadratic coefficient `k_FL = π² c / (18 β²)`. -/
def k_FL_BTZ (pi c beta : F) : F := (pi * pi) * c / ((18 : F) * (beta * beta))

theorem s_BH_BTZ_pos {pi c beta : F} (hpi : 0 < pi) (hc : 0 < c) (hbeta : 0 < beta) :
    0 < s_BH_BTZ pi c beta :=
  div_pos (mul_pos hpi hc) (mul_pos (ofNat_pos (n := 3) (by decide)) hbeta)
theorem T00_CFT_pos {pi c beta : F} (hpi : 0 < pi) (hc : 0 < c) (hbeta : 0 < beta) :
    0 < T00_CFT pi c beta :=
  div_pos (mul_pos hpi hc) (mul_pos (ofNat_pos (n := 6) (by decide)) (mul_pos hbeta hbeta))

/-- 1+1D Cardy / Smarr entropy-energy identity: `s_BH = 2 β T₀₀`. -/
theorem btz_cardy_smarr_identity (pi c beta : F) (hbeta : beta ≠ 0) :
    s_BH_BTZ pi c beta = (2 : F) * beta * T00_CFT pi c beta := by
  unfold s_BH_BTZ T00_CFT; symm
  rw [show (6 : F) * (beta * beta) = ((3 : F) * beta) * ((2 : F) * beta) by
        rw [show (6 : F) = (2 : F) * 3 from ofNat_mul 2 3]; ac_rfl,
      ← div_div, mul_comm ((2 : F) * beta), div_mul_cancel _ (mul_ne_zero two_ne_zero hbeta)]

/-- Holographic entanglement first-law coefficient: `k_FL = (π / 3) T₀₀`. -/
theorem btz_entanglement_first_law_coeff (pi c beta : F) :
    k_FL_BTZ pi c beta = (pi / (3 : F)) * T00_CFT pi c beta := by
  unfold k_FL_BTZ T00_CFT
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      show (18 : F) = (3 : F) * 6 from ofNat_mul 3 6, mul_assoc (3 : F) 6, inv_mul]; ac_rfl

/-- Squared Cardy formula: `s_BH² = (2π c / 3) T₀₀`. -/
theorem btz_cardy_formula_sq (pi c beta : F) :
    s_BH_BTZ pi c beta * s_BH_BTZ pi c beta = ((2 : F) * pi * c / (3 : F)) * T00_CFT pi c beta := by
  unfold s_BH_BTZ T00_CFT; rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hL : Field.inv ((3 : F) * beta) * Field.inv ((3 : F) * beta) = Field.inv ((9 : F) * (beta * beta)) := by
    rw [← inv_mul]; congr 1; rw [show (9 : F) = (3 : F) * 3 from ofNat_mul 3 3]; ac_rfl
  have hR : (2 : F) * Field.inv (3 : F) * Field.inv ((6 : F) * (beta * beta)) = Field.inv ((9 : F) * (beta * beta)) := by
    rw [mul_assoc (2 : F), ← inv_mul, ← mul_assoc (3 : F) 6,
        show (3 : F) * 6 = 18 from (ofNat_mul 3 6).symm, show (18 : F) = (2 : F) * 9 from ofNat_mul 2 9,
        mul_assoc (2 : F) 9, inv_mul, ← mul_assoc, mul_inv_cancel two_ne_zero, one_mul]
  calc pi * c * Field.inv ((3 : F) * beta) * (pi * c * Field.inv ((3 : F) * beta))
      = (pi * c * pi * c) * (Field.inv ((3 : F) * beta) * Field.inv ((3 : F) * beta)) := by ac_rfl
    _ = (pi * c * pi * c) * ((2 : F) * Field.inv (3 : F) * Field.inv ((6 : F) * (beta * beta))) := by rw [hL, hR]
    _ = (2 : F) * pi * c * Field.inv (3 : F) * (pi * c * Field.inv ((6 : F) * (beta * beta))) := by ac_rfl

/-- Combined Holographic BTZ & Entanglement First Law identities (`π, c, β > 0`). -/
theorem holographic_btz_first_law_identity (pi c beta : F)
    (_hpi : 0 < pi) (_hc : 0 < c) (hbeta : 0 < beta) :
    s_BH_BTZ pi c beta = (2 : F) * beta * T00_CFT pi c beta ∧
    k_FL_BTZ pi c beta = (pi / (3 : F)) * T00_CFT pi c beta ∧
    s_BH_BTZ pi c beta * s_BH_BTZ pi c beta = ((2 : F) * pi * c / (3 : F)) * T00_CFT pi c beta :=
  ⟨btz_cardy_smarr_identity pi c beta (ne_of_gt hbeta),
   btz_entanglement_first_law_coeff pi c beta, btz_cardy_formula_sq pi c beta⟩

/-! ## Part 3: Lattice Graviton IR Dispersion Anisotropy -/

/-- Wavevector squared norm `k² = kx² + ky² + kz²`. -/
def k_sq (kx ky kz : F) : F := kx * kx + ky * ky + kz * kz
/-- Quartic cubic-lattice invariant `k⁴_lat = kx⁴ + ky⁴ + kz⁴`. -/
def k_pow4 (kx ky kz : F) : F := (kx * kx) * (kx * kx) + (ky * ky) * (ky * ky) + (kz * kz) * (kz * kz)
/-- 4th-order lattice dispersion polynomial `c_eff²(k) = k² - (1/12)(kx⁴ + ky⁴ + kz⁴)`. -/
def c_eff_sq (kx ky kz : F) : F := k_sq kx ky kz - (1 / (12 : F)) * k_pow4 kx ky kz
/-- Fractional dispersion deficit `(k² - c_eff²) / k²`. -/
def disp_deficit (kx ky kz : F) : F := (k_sq kx ky kz - c_eff_sq kx ky kz) / k_sq kx ky kz

theorem disp_deficit_eq (kx ky kz : F) :
    disp_deficit kx ky kz = k_pow4 kx ky kz / ((12 : F) * k_sq kx ky kz) := by
  unfold disp_deficit c_eff_sq
  rw [show k_sq kx ky kz - (k_sq kx ky kz - (1 / (12 : F)) * k_pow4 kx ky kz) = (1 / (12 : F)) * k_pow4 kx ky kz by
    rw [sub_eq_add_neg, neg_sub, sub_eq_add_neg, add_comm ((1 / (12 : F)) * k_pow4 kx ky kz),
        ← add_assoc, add_right_neg, zero_add], div_mul_eq_mul_div, one_mul, div_div]

private theorem disp_deficit_equal_axes (m d s ksq kx ky kz : F) (hs : s ≠ 0)
    (hd : (12 : F) * m = d) (hk2 : ksq = m * (s * s))
    (hsq : k_sq kx ky kz = m * (s * s)) (hp4 : k_pow4 kx ky kz = m * ((s * s) * (s * s))) :
    disp_deficit kx ky kz = ksq / d := by
  rw [disp_deficit_eq, hsq, hp4, ← mul_assoc m (s * s) (s * s), ← mul_assoc (12 : F) m (s * s), hd,
      mul_comm d (s * s), ← div_div, mul_div_cancel (m * (s * s)) (mul_ne_zero hs hs), ← hk2]

/-- `[1,0,0]` axis dispersion deficit equals `k² / 12`. -/
theorem lattice_disp_deficit_100 (k : F) (hk : k ≠ 0) : disp_deficit k 0 0 = (k * k) / (12 : F) :=
  disp_deficit_equal_axes 1 12 k (k * k) k 0 0 hk (mul_one 12) (one_mul _).symm
    (by unfold k_sq; rw [zero_mul, add_zero, add_zero, one_mul])
    (by unfold k_pow4; rw [zero_mul, zero_mul, add_zero, add_zero, one_mul])

/-- `[1,1,0]` face-diagonal dispersion deficit equals `k² / 24` (`k² = 2 s²`). -/
theorem lattice_disp_deficit_110 (s ksq : F) (hs : s ≠ 0) (hk2 : ksq = (2 : F) * (s * s)) :
    disp_deficit s s 0 = ksq / (24 : F) :=
  disp_deficit_equal_axes 2 24 s ksq s s 0 hs (ofNat_mul 12 2).symm hk2
    (by unfold k_sq; rw [zero_mul, add_zero, two_eq_one_add_one, right_distrib, one_mul])
    (by unfold k_pow4; rw [zero_mul, zero_mul, add_zero, two_eq_one_add_one, right_distrib, one_mul])

/-- `[1,1,1]` body-diagonal dispersion deficit equals `k² / 36` (`k² = 3 s²`). -/
theorem lattice_disp_deficit_111 (s ksq : F) (hs : s ≠ 0) (hk2 : ksq = (3 : F) * (s * s)) :
    disp_deficit s s s = ksq / (36 : F) :=
  disp_deficit_equal_axes 3 36 s ksq s s s hs (ofNat_mul 12 3).symm hk2
    (by unfold k_sq; rw [show (3 : F) = 2 + 1 from rfl, right_distrib, two_eq_one_add_one, right_distrib, one_mul])
    (by unfold k_pow4; rw [show (3 : F) = 2 + 1 from rfl, right_distrib, two_eq_one_add_one, right_distrib, one_mul])

/-- Exact lattice graviton IR dispersion anisotropy across `[1,0,0]`, `[1,1,0]`, `[1,1,1]`:
    deficits `k²/12 > k²/24 > k²/36`, anisotropy gap `k²/18`, and speed shift `k²/36`. -/
theorem lattice_graviton_ir_dispersion_bound (k s2 s3 ksq : F)
    (hk : k ≠ 0) (hs2 : s2 ≠ 0) (hs3 : s3 ≠ 0)
    (h1 : ksq = k * k) (h2 : ksq = (2 : F) * (s2 * s2)) (h3 : ksq = (3 : F) * (s3 * s3)) :
    disp_deficit k 0 0 = ksq / (12 : F) ∧ disp_deficit s2 s2 0 = ksq / (24 : F) ∧
    disp_deficit s3 s3 s3 = ksq / (36 : F) ∧
    disp_deficit k 0 0 - disp_deficit s3 s3 s3 = ksq / (18 : F) ∧
    disp_deficit k 0 0 / (2 : F) - disp_deficit s3 s3 s3 / (2 : F) = ksq / (36 : F) ∧
    disp_deficit s3 s3 s3 < disp_deficit s2 s2 0 ∧ disp_deficit s2 s2 0 < disp_deficit k 0 0 := by
  have d1 := lattice_disp_deficit_100 k hk; rw [← h1] at d1
  have d2 := lattice_disp_deficit_110 s2 ksq hs2 h2
  have d3 := lattice_disp_deficit_111 s3 ksq hs3 h3
  have h12 : (12 : F) ≠ 0 := ofNat_ne_zero (n := 12) (by decide)
  have h18 : (18 : F) ≠ 0 := ofNat_ne_zero (n := 18) (by decide)
  have h36 : (36 : F) ≠ 0 := ofNat_ne_zero (n := 36) (by decide)
  have hgap : ksq / (12 : F) - ksq / (36 : F) = ksq / (18 : F) := by
    apply mul_right_cancel h36; rw [sub_mul, div_mul_cancel ksq h36,
      show (ksq / (12 : F)) * 36 = ksq * 3 by rw [show (36 : F) = (12 : F) * 3 from ofNat_mul 12 3, ← mul_assoc, div_mul_cancel ksq h12],
      show (ksq / (18 : F)) * 36 = ksq * 2 by rw [show (36 : F) = (18 : F) * 2 from ofNat_mul 18 2, ← mul_assoc, div_mul_cancel ksq h18],
      show (3 : F) = 2 + 1 from rfl, left_distrib, mul_one, add_sub_cancel]
  have hksq : 0 < ksq := by rw [h1]; exact sq_pos_of_ne_zero hk
  have hdiv_lt : ∀ {a b : F}, 0 < a → a < b → ksq / b < ksq / a := fun {a b} ha hab => by
    have hb := lt_trans ha hab
    have h := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hab (inv_pos (mul_pos ha hb))) hksq
    rw [show a * Field.inv (a * b) = Field.inv b by rw [inv_mul, ← mul_assoc, mul_inv_cancel (ne_of_gt ha), one_mul],
        show b * Field.inv (a * b) = Field.inv a by rw [inv_mul, mul_comm (Field.inv a), ← mul_assoc, mul_inv_cancel (ne_of_gt hb), one_mul]] at h
    exact h
  have h12_24 : (12 : F) < 24 := by
    rw [show (24 : F) = 12 + 12 from ofNat_add 12 12]; have h := add_lt_add_left (12 : F) (ofNat_pos (n := 12) (by decide)); rw [add_zero] at h; exact h
  have h24_36 : (24 : F) < 36 := by
    rw [show (36 : F) = 24 + 12 from ofNat_add 24 12]; have h := add_lt_add_left (24 : F) (ofNat_pos (n := 12) (by decide)); rw [add_zero] at h; exact h
  exact ⟨d1, d2, d3, by rw [d1, d3]; exact hgap,
         by rw [d1, d3, ← sub_div, hgap, div_div, show (18 : F) * 2 = 36 from (ofNat_mul 18 2).symm],
         by rw [d3, d2]; exact hdiv_lt (ofNat_pos (n := 24) (by decide)) h24_36,
         by rw [d2, d1]; exact hdiv_lt (ofNat_pos (n := 12) (by decide)) h12_24⟩

/-- Global 3D cubic-symmetry envelope: for EVERY nonzero `(kx, ky, kz)`,
    `k² / 36 ≤ disp_deficit(kx, ky, kz) ≤ k² / 12` (`[1,1,1]` global min, `[1,0,0]` global max). -/
theorem lattice_disp_deficit_global_bounds (kx ky kz : F) (hpos : 0 < k_sq kx ky kz) :
    k_sq kx ky kz / (36 : F) ≤ disp_deficit kx ky kz ∧
    disp_deficit kx ky kz ≤ k_sq kx ky kz / (12 : F) := by
  let a : F := kx * kx; let b : F := ky * ky; let c : F := kz * kz; let S : F := a + b + c
  have ha := sq_nonneg kx; have hb := sq_nonneg ky; have hc := sq_nonneg kz
  have h12 : (0 : F) < 12 := ofNat_pos (n := 12) (by decide)
  have h36 : (0 : F) < 36 := ofNat_pos (n := 36) (by decide)
  have hden : 0 < (12 : F) * S := mul_pos h12 hpos
  have h_upper : a * a + b * b + c * c ≤ S * S := by
    have haS : a ≤ S := by have h := add_le_add_left a (add_nonneg hb hc); rw [add_zero, show a + (b + c) = S by show a + (b + c) = a + b + c; ac_rfl] at h; exact h
    have hbS : b ≤ S := by have h := add_le_add_left b (add_nonneg ha hc); rw [add_zero, show b + (a + c) = S by show b + (a + c) = a + b + c; ac_rfl] at h; exact h
    have hcS : c ≤ S := by have h := add_le_add_right c (add_nonneg ha hb); rw [zero_add] at h; exact h
    have hsum := add_le_add (add_le_add (mul_le_mul_of_nonneg_left haS ha) (mul_le_mul_of_nonneg_left hbS hb)) (mul_le_mul_of_nonneg_left hcS hc)
    rw [← right_distrib, ← right_distrib] at hsum; exact hsum
  have h_lower : S * S ≤ (3 : F) * (a * a + b * b + c * c) := by
    let u : Fin 3 → F := fun i => match i.val with | 0 => a | 1 => b | _ => c
    have hcs := cauchy_schwarz u (fun _ => (1 : F))
    have h3e : ∀ f : Fin 3 → F, finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ :=
      fun f => by simp only [finSum_succ, finSum_zero_n, zero_add]; rfl
    rw [h3e, h3e, h3e] at hcs; simp only [u, mul_one] at hcs
    rw [show (1 : F) + 1 + 1 = 3 from rfl, mul_comm _ (3 : F)] at hcs; exact hcs
  rw [disp_deficit_eq]
  change S / (36 : F) ≤ (a * a + b * b + c * c) / ((12 : F) * S) ∧ (a * a + b * b + c * c) / ((12 : F) * S) ≤ S / (12 : F)
  refine ⟨?_, by rw [div_le_iff hden, ← mul_assoc (S / (12 : F)), div_mul_cancel S (ne_of_gt h12)]; exact h_upper⟩
  rw [le_div_iff hden, div_mul_eq_mul_div, div_le_iff h36,
      show S * ((12 : F) * S) = (12 : F) * (S * S) by ac_rfl,
      show (a * a + b * b + c * c) * 36 = (12 : F) * (3 * (a * a + b * b + c * c)) by
        rw [show (36 : F) = (12 : F) * 3 from ofNat_mul 12 3]; ac_rfl]
  exact mul_le_mul_of_nonneg_left h_lower (le_of_lt h12)

end HolographicAndADM
end QuantumGR
