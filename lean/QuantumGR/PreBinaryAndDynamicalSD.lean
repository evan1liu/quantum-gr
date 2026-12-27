import QuantumGR.FieldAlgebra
import QuantumGR.ComputationalSpacetime
import QuantumGR.SuperdeterministicSpacetime

/-!
# QuantumGR.PreBinaryAndDynamicalSD
Wave 14 machine-checked foundations over any `OrderedField F`, arbitrary finite alphabets,
and unlabeled relational causal posets (30 theorems, zero `sorry`/custom axioms):
alphabet/relabeling Bell-Hall invariance, dynamical past-light-cone contraction & Bernoulli
horizon obstruction, base-d clock-throttled GR geodesics, and unlabeled causal poset automorphisms.
-/

namespace QuantumGR

section AlphabetAndDynamicalSD

variable {F : Type u} [OrderedField F]
local instance : Std.Associative (α := F) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := F) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := F) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := F) (· * ·) := ⟨mul_comm⟩

-- 1. Alphabet & Relabeling Invariance of Bell / Hall / No-Signaling Bounds (8)
theorem tvDist_reindex {n : Nat} (π π_inv : Fin n → Fin n)
    (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i) (p q : Fin n → F) :
    tvDist (p ∘ π) (q ∘ π) = tvDist p q :=
  congrArg _ (finSum_reindex π π_inv hR hL (fun i => abs (p i - q i)))
theorem hvCorr_reindex {n : Nat} (π π_inv : Fin n → Fin n)
    (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i) (p a b : Fin n → F) :
    hvCorr (p ∘ π) (a ∘ π) (b ∘ π) = hvCorr p a b :=
  finSum_reindex π π_inv hR hL (fun i => p i * (a i * b i))
theorem sdChshCorr_reindex {n : Nat} (π π_inv : Fin n → Fin n)
    (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i)
    (p00 p01 p10 p11 a0 a1 b0 b1 : Fin n → F) :
    sdChshCorr (p00 ∘ π) (p01 ∘ π) (p10 ∘ π) (p11 ∘ π) (a0 ∘ π) (a1 ∘ π) (b0 ∘ π) (b1 ∘ π) =
      sdChshCorr p00 p01 p10 p11 a0 a1 b0 b1 := by
  unfold sdChshCorr; rw [hvCorr_reindex π π_inv hL hR, hvCorr_reindex π π_inv hL hR,
      hvCorr_reindex π π_inv hL hR, hvCorr_reindex π π_inv hL hR]
theorem marginal_reindex {n : Nat} (π π_inv : Fin n → Fin n)
    (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i) (p a : Fin n → F) :
    finSum (fun i => p (π i) * a (π i)) = finSum (fun i => p i * a i) :=
  finSum_reindex π π_inv hR hL (fun i => p i * a i)
theorem dary_bell_bound_invariant {d : Nat} (p a0 a1 b0 b1 : Fin d → F)
    (hp : ∀ i, 0 ≤ p i) (hsum : finSum p = 1)
    (ha0 : ∀ i, a0 i = 1 ∨ a0 i = -(1 : F)) (ha1 : ∀ i, a1 i = 1 ∨ a1 i = -(1 : F))
    (hb0 : ∀ i, b0 i = 1 ∨ b0 i = -(1 : F)) (hb1 : ∀ i, b1 i = 1 ∨ b1 i = -(1 : F)) :
    abs (sdChshCorr p p p p a0 a1 b0 b1) ≤ (2 : F) :=
  bell_anchor_abs_le_two p a0 a1 b0 b1 hp hsum ha0 ha1 hb0 hb1
theorem dary_hall_bound_invariant {d : Nat} (p00 p01 p10 p11 a0 a1 b0 b1 : Fin d → F) {D : F}
    (hp00 : ∀ i, 0 ≤ p00 i) (hsum00 : finSum p00 = 1)
    (ha0 : ∀ i, a0 i = 1 ∨ a0 i = -(1 : F)) (ha1 : ∀ i, a1 i = 1 ∨ a1 i = -(1 : F))
    (hb0 : ∀ i, b0 i = 1 ∨ b0 i = -(1 : F)) (hb1 : ∀ i, b1 i = 1 ∨ b1 i = -(1 : F))
    (h01 : tvDist p01 p00 ≤ D) (h10 : tvDist p10 p00 ≤ D) (h11 : tvDist p11 p00 ≤ D) :
    abs (sdChshCorr p00 p01 p10 p11 a0 a1 b0 b1) ≤ (2 : F) + (6 : F) * D :=
  hall_chsh_universal_upper_bound p00 p01 p10 p11 a0 a1 b0 b1 hp00 hsum00 ha0 ha1 hb0 hb1 h01 h10 h11

theorem nonbinary_cannot_escape_bell {d : Nat} (p a0 a1 b0 b1 : Fin d → F)
    (hp : ∀ i, 0 ≤ p i) (hsum : finSum p = 1)
    (ha0 : ∀ i, a0 i = 1 ∨ a0 i = -(1 : F)) (ha1 : ∀ i, a1 i = 1 ∨ a1 i = -(1 : F))
    (hb0 : ∀ i, b0 i = 1 ∨ b0 i = -(1 : F)) (hb1 : ∀ i, b1 i = 1 ∨ b1 i = -(1 : F)) :
    let S := sdChshCorr p p p p a0 a1 b0 b1
    S * S ≤ (4 : F) ∧ S * S < (8 : F) := by
  intro S
  have hS := dary_bell_bound_invariant p a0 a1 b0 b1 hp hsum ha0 ha1 hb0 hb1
  have hsq : abs S * abs S = S * S :=
    Or.elim (le_total 0 S) (fun h => by rw [abs_of_nonneg h]) (fun h => by rw [abs_of_nonpos h, neg_mul_neg])
  have h4 : S * S ≤ (4 : F) := by
    rw [← hsq, show (4 : F) = (2 : F) * (2 : F) from ofNat_mul 2 2]
    exact le_trans (mul_le_mul_of_nonneg_left hS (abs_nonneg S)) (mul_le_mul_of_nonneg_right hS (le_of_lt zero_lt_two))
  have h48 : (4 : F) < (8 : F) := by
    rw [show (8 : F) = (4 : F) + (4 : F) from ofNat_add 4 4]
    have h := add_lt_add_left (4 : F) (ofNat_pos (F := F) (n := 4) (by omega)); rwa [add_zero] at h
  exact ⟨h4, lt_of_le_of_lt h4 h48⟩

theorem relabeling_preserves_zero_signaling {n : Nat} (π π_inv : Fin n → Fin n)
    (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i) (p0 p1 a : Fin n → F)
    (hns : finSum (fun i => p0 i * a i) = finSum (fun i => p1 i * a i)) :
    finSum (fun i => p0 (π i) * a (π i)) = finSum (fun i => p1 (π i) * a (π i)) := by
  rw [marginal_reindex π π_inv hL hR, marginal_reindex π π_inv hL hR, hns]

-- 2. Dynamical Past-Light-Cone Contraction & Cosmic Bell Horizon Obstruction (8)
def powF (x : F) : Nat → F | 0 => 1 | k + 1 => x * powF x k
private theorem powF_pos {x : F} (hx : 0 < x) : ∀ k, 0 < powF x k
  | 0 => zero_lt_one | k + 1 => mul_pos hx (powF_pos hx k)
private theorem ofNat_nonneg (k : Nat) : (0 : F) ≤ OfNat.ofNat k :=
  match k with | 0 => le_refl 0 | _ + 1 => le_of_lt (ofNat_pos (Nat.succ_ne_zero _))
theorem powF_nonneg {x : F} (hx : 0 ≤ x) : ∀ k, 0 ≤ powF x k
  | 0 => zero_le_one | k + 1 => mul_nonneg hx (powF_nonneg hx k)
theorem powF_le_one {x : F} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ k, powF x k ≤ 1
  | 0 => le_refl 1 | k + 1 => le_trans (mul_le_mul_of_nonneg_left (powF_le_one hx0 hx1 k) hx0) (by rwa [mul_one])
theorem powF_strict_anti_mono {x : F} (hx0 : 0 < x) (hx1 : x < 1) (k : Nat) : powF x (k + 1) < powF x k := by
  have h := mul_lt_mul_of_pos_right hx1 (powF_pos hx0 k); rwa [one_mul] at h
theorem powF_add (x : F) (m n : Nat) : powF x (m + n) = powF x m * powF x n := by
  induction m with
  | zero => rw [Nat.zero_add]; show powF x n = 1 * powF x n; rw [one_mul]
  | succ k ih => rw [Nat.succ_add]; show x * powF x (k + n) = (x * powF x k) * powF x n; rw [ih, mul_assoc]

theorem dynamical_tv_decay_iter {D : Nat → F} {γ : F}
    (hγ : 0 ≤ γ) (hstep : ∀ t, D (t + 1) ≤ γ * D t) : ∀ k, D k ≤ powF γ k * D 0
  | 0 => by show D 0 ≤ 1 * D 0; rw [one_mul]; exact le_refl _
  | k + 1 => le_trans (hstep k) (by
      show γ * D k ≤ (γ * powF γ k) * D 0; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (dynamical_tv_decay_iter hγ hstep k) hγ)

theorem dynamical_chsh_decay_bound {S D : Nat → F} {γ : F} {k : Nat}
    (hS : abs (S k) ≤ (2 : F) + (6 : F) * D k) (hD : D k ≤ powF γ k * D 0) :
    abs (S k) ≤ (2 : F) + (6 : F) * (powF γ k * D 0) :=
  le_trans hS (add_le_add_left (2 : F) (mul_le_mul_of_nonneg_left hD (le_of_lt (ofNat_pos (n := 6) (by omega)))))

theorem chaos_bernoulli_chsh_ceiling {δ D0 ε : F} (k : Nat) (hδ : 0 < δ) (hD0 : 0 ≤ D0)
    (hcap : (6 : F) * D0 < ε * ((1 : F) + (OfNat.ofNat k : F) * δ)) :
    powF ((1 : F) / ((1 : F) + δ)) k * ((1 : F) + (OfNat.ofNat k : F) * δ) ≤ (1 : F) ∧
      (2 : F) + (6 : F) * (powF ((1 : F) / ((1 : F) + δ)) k * D0) < (2 : F) + ε := by
  let γ : F := (1 : F) / ((1 : F) + δ)
  have h1d : (0 : F) < (1 : F) + δ := add_pos zero_lt_one hδ
  have hγ0 : 0 ≤ γ := div_nonneg zero_le_one (le_of_lt h1d)
  have hγm : γ * ((1 : F) + δ) = 1 := div_mul_cancel (1 : F) (ne_of_gt h1d)
  have hbern : ∀ m : Nat, powF γ m * ((1 : F) + (OfNat.ofNat m : F) * δ) ≤ (1 : F) := by
    intro m; induction m with
    | zero => show (1 : F) * ((1 : F) + (0 : F) * δ) ≤ 1; rw [zero_mul, add_zero, one_mul]; exact le_refl 1
    | succ j ih =>
      have hlin : (1 : F) + (OfNat.ofNat (j + 1) : F) * δ ≤ ((1 : F) + δ) * ((1 : F) + (OfNat.ofNat j : F) * δ) := by
        rw [show ((1 : F) + δ) * ((1 : F) + (OfNat.ofNat j : F) * δ) =
              ((1 : F) + (OfNat.ofNat (j + 1) : F) * δ) + δ * ((OfNat.ofNat j : F) * δ) by
          rw [show (OfNat.ofNat (j + 1) : F) = (OfNat.ofNat j : F) + 1 from ofNat_add_one j,
              right_distrib, one_mul, left_distrib, mul_one, right_distrib, one_mul]; ac_rfl]
        have hle := add_le_add_left ((1 : F) + (OfNat.ofNat (j + 1) : F) * δ)
          (mul_nonneg (le_of_lt hδ) (mul_nonneg (ofNat_nonneg j) (le_of_lt hδ)))
        rwa [add_zero] at hle
      have hred : powF γ (j + 1) * (((1 : F) + δ) * ((1 : F) + (OfNat.ofNat j : F) * δ)) =
          powF γ j * ((1 : F) + (OfNat.ofNat j : F) * δ) := by
        show (γ * powF γ j) * (((1 : F) + δ) * ((1 : F) + (OfNat.ofNat j : F) * δ)) = _
        calc _ = (γ * ((1 : F) + δ)) * (powF γ j * ((1 : F) + (OfNat.ofNat j : F) * δ)) := by ac_rfl
          _ = _ := by rw [hγm, one_mul]
      exact le_trans (mul_le_mul_of_nonneg_left hlin (powF_nonneg hγ0 (j + 1))) (hred ▸ ih)
  refine ⟨hbern k, ?_⟩
  let B : F := (1 : F) + (OfNat.ofNat k : F) * δ
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (ofNat_nonneg k) (le_of_lt hδ))
  have hprod : ((6 : F) * (powF γ k * D0)) * B < ε * B := by
    have h1 := mul_le_mul_of_nonneg_right (hbern k) (mul_nonneg (le_of_lt (ofNat_pos (n := 6) (by omega))) hD0)
    rw [one_mul] at h1
    exact lt_of_le_of_lt (by rw [show ((6 : F) * (powF γ k * D0)) * B = (powF γ k * B) * ((6 : F) * D0) by ac_rfl]; exact h1) hcap
  have hlt := mul_lt_mul_of_pos_right hprod (inv_pos hB)
  rw [mul_assoc _ B (Field.inv B), mul_assoc ε B (Field.inv B), mul_inv_cancel (ne_of_gt hB), mul_one, mul_one] at hlt
  exact add_lt_add_left (2 : F) hlt

theorem sd_survival_requires_noncontractive {S_star Sk Dk : F}
    (h2 : (2 : F) < S_star) (hS : S_star ≤ abs Sk) (hHall : abs Sk ≤ (2 : F) + (6 : F) * Dk) :
    (0 : F) < (S_star - (2 : F)) / (6 : F) ∧ (S_star - (2 : F)) / (6 : F) ≤ Dk := by
  have h6 : (0 : F) < (6 : F) := ofNat_pos (n := 6) (by omega)
  refine ⟨div_pos (sub_pos.mpr h2) h6, (div_le_iff h6).mpr ?_⟩
  rw [mul_comm]; have hsub := add_le_add_right (-(2 : F)) (le_trans hS hHall)
  rwa [← sub_eq_add_neg, add_comm (2 : F), add_assoc, add_right_neg, add_zero] at hsub

-- 3. Alphabet-Independent Base-d Deterministic Clock-Throttled GR Geodesics (7)
private theorem dary_shapiro_cancel {d L Phi : F} (hd : 0 < d) :
    (L * d) / (d * ((1 : F) - Phi)) = L / ((1 : F) - Phi) := by
  rw [div_eq_mul_inv, inv_mul,
      show L * d * (Field.inv d * Field.inv ((1 : F) - Phi)) = (d * Field.inv d) * (L * Field.inv ((1 : F) - Phi)) by ac_rfl,
      mul_inv_cancel (ne_of_gt hd), one_mul, ← div_eq_mul_inv]

theorem dary_normalized_speed_invariant {d c_eff : F} (hd : 0 < d) : (d * c_eff) / d = c_eff := by
  rw [mul_comm, mul_div_cancel c_eff (ne_of_gt hd)]
theorem dary_carry_rem_bound {d r : F} (hd : 0 < d) (hr0 : 0 ≤ r) (hrd : r < d) :
    0 ≤ r / d ∧ r / d < (1 : F) := by
  refine ⟨div_nonneg hr0 (le_of_lt hd), ?_⟩
  have h := mul_lt_mul_of_pos_right hrd (inv_pos hd); rwa [← div_eq_mul_inv, mul_inv_cancel (ne_of_gt hd)] at h
theorem dary_clockAccum_err_lt_one {d v t r : F} (hd : 0 < d) (hr0 : 0 ≤ r) (hrd : r < d) :
    abs ((d * v * t - r) / d - v * t) < (1 : F) := by
  have ⟨h0, h1⟩ := dary_carry_rem_bound hd hr0 hrd
  rw [sub_div, mul_assoc d v t, dary_normalized_speed_invariant hd]; exact clockAccum_err_lt_one h0 h1
theorem dary_clockAccum_scaled_err_bound {a d v t r : F}
    (ha : 0 < a) (hd : 0 < d) (hr0 : 0 ≤ r) (hrd : r < d) :
    abs (a * ((d * v * (t / a) - r) / d) - v * t) < a := by
  have ⟨h0, h1⟩ := dary_carry_rem_bound hd hr0 hrd
  rw [sub_div, mul_assoc d v (t / a), dary_normalized_speed_invariant hd]; exact clockAccum_scaled_err_bound ha h0 h1
theorem dary_shapiro_delay_base_invariant {d L Phi : F} (hd : 0 < d) (h1 : Phi < 1) :
    (L * d) / (d * ((1 : F) - Phi)) - L = L * Phi / ((1 : F) - Phi) := by
  rw [dary_shapiro_cancel hd,
      show L / ((1 : F) - Phi) - L = L * shapiroExcess Phi by unfold shapiroExcess; rw [mul_sub, mul_div_assoc, mul_one],
      clockGravity_shapiro_excess_exact (ne_of_lt h1), mul_div_assoc]
theorem dary_shapiro_pos_and_monotone {d L Phi1 Phi2 : F}
    (hd : 0 < d) (hL : 0 < L) (h0 : 0 < Phi1) (h12 : Phi1 < Phi2) (h2 : Phi2 < 1) :
    (0 : F) < (L * d) / (d * ((1 : F) - Phi1)) - L ∧
      (L * d) / (d * ((1 : F) - Phi1)) - L < (L * d) / (d * ((1 : F) - Phi2)) - L := by
  rw [dary_shapiro_cancel hd, dary_shapiro_cancel hd]
  exact ⟨clockAccum_shapiro_pos hL h0 (lt_trans h12 h2), add_lt_add_right (-L) (clockAccum_shapiro_monotone hL h12 h2)⟩

theorem dary_vs_binary_trajectory_gap {a d1 d2 v t r1 r2 : F}
    (ha : 0 < a) (hd1 : 0 < d1) (hd2 : 0 < d2) (hr1_0 : 0 ≤ r1) (hr1_d : r1 < d1) (hr2_0 : 0 ≤ r2) (hr2_d : r2 < d2) :
    abs (a * ((d1 * v * (t / a) - r1) / d1) - a * ((d2 * v * (t / a) - r2) / d2)) < (2 : F) * a := by
  let x1 := a * ((d1 * v * (t / a) - r1) / d1); let x2 := a * ((d2 * v * (t / a) - r2) / d2)
  have hsplit : x1 - x2 = (x1 - v * t) + -(x2 - v * t) := by
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    calc x1 + -x2 = (x1 + -x2) + (-(v * t) + v * t) := by rw [add_left_neg, add_zero]
      _ = (x1 + -(v * t)) + (-x2 + v * t) := by ac_rfl
  have htri : abs (x1 - x2) ≤ abs (x1 - v * t) + abs (x2 - v * t) := by
    rw [hsplit]; exact le_trans (abs_add_le _ _) (by rw [abs_neg]; exact le_refl _)
  have hlt := add_lt_add (dary_clockAccum_scaled_err_bound (v := v) (t := t) ha hd1 hr1_0 hr1_d)
                         (dary_clockAccum_scaled_err_bound (v := v) (t := t) ha hd2 hr2_0 hr2_d)
  rw [show a + a = (2 : F) * a by rw [two_eq_one_add_one, right_distrib, one_mul]] at hlt
  exact lt_of_le_of_lt htri hlt

end AlphabetAndDynamicalSD

-- 4. Pre-Binary Unlabeled Relational Causal Poset Automorphism Invariance (7)
section UnlabeledCausalPoset

def CausalIso {V : Type u} {W : Type v} (precV : V → V → Prop) (precW : W → W → Prop) (f : V → W) (g : W → V) : Prop :=
  (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧ (∀ x y, precV x y ↔ precW (f x) (f y))

def isCausalChain {V : Type u} (prec : V → V → Prop) : List V → Prop
  | [] => True | [_] => True | x :: y :: xs => prec x y ∧ isCausalChain prec (y :: xs)

theorem causalIso_refl {V : Type u} (precV : V → V → Prop) : CausalIso precV precV id id :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩
theorem causalIso_symm {V : Type u} {W : Type v} {precV : V → V → Prop} {precW : W → W → Prop}
    {f : V → W} {g : W → V} (h : CausalIso precV precW f g) : CausalIso precW precV g f :=
  ⟨h.2.1, h.1, fun x y => by have h1 := (h.2.2 (g x) (g y)).symm; rwa [h.2.1 x, h.2.1 y] at h1⟩
theorem causalIso_trans {U : Type u} {V : Type v} {W : Type w}
    {precU : U → U → Prop} {precV : V → V → Prop} {precW : W → W → Prop}
    {f1 : U → V} {g1 : V → U} {f2 : V → W} {g2 : W → V}
    (h1 : CausalIso precU precV f1 g1) (h2 : CausalIso precV precW f2 g2) :
    CausalIso precU precW (f2 ∘ f1) (g1 ∘ g2) :=
  ⟨fun x => by simp only [Function.comp]; rw [h2.1, h1.1],
   fun y => by simp only [Function.comp]; rw [h1.2.1, h2.2.1],
   fun x y => (h1.2.2 x y).trans (h2.2.2 (f1 x) (f1 y))⟩
theorem causalInterval_iso_iff {V : Type u} {W : Type v} {precV : V → V → Prop} {precW : W → W → Prop}
    {f : V → W} {g : W → V} (h : CausalIso precV precW f g) (x y z : V) :
    (precV x z ∧ precV z y) ↔ (precW (f x) (f z) ∧ precW (f z) (f y)) :=
  ⟨fun ⟨h1, h2⟩ => ⟨(h.2.2 x z).mp h1, (h.2.2 z y).mp h2⟩, fun ⟨h1, h2⟩ => ⟨(h.2.2 x z).mpr h1, (h.2.2 z y).mpr h2⟩⟩
theorem causalChain_iso_preserves {V : Type u} {W : Type v} {precV : V → V → Prop} {precW : W → W → Prop}
    {f : V → W} {g : W → V} (h : CausalIso precV precW f g) (xs : List V) :
    (isCausalChain precV xs ↔ isCausalChain precW (xs.map f)) ∧ (xs.map f).length = xs.length := by
  refine ⟨?_, List.length_map ..⟩
  match xs with
  | [] => exact Iff.rfl | [_] => exact Iff.rfl
  | x :: y :: rest =>
    have ih := (causalChain_iso_preserves h (y :: rest)).1
    exact ⟨fun ⟨hxy, hr⟩ => ⟨(h.2.2 x y).mp hxy, ih.mp hr⟩, fun ⟨hxy, hr⟩ => ⟨(h.2.2 x y).mpr hxy, ih.mpr hr⟩⟩
theorem causal_irrefl_iso {V : Type u} {W : Type v} {precV : V → V → Prop} {precW : W → W → Prop}
    {f : V → W} {g : W → V} (h : CausalIso precV precW f g) : (∀ x, ¬ precV x x) ↔ (∀ y, ¬ precW y y) :=
  ⟨fun hirr y hy => hirr (g y) ((h.2.2 (g y) (g y)).mpr (by rwa [h.2.1 y])),
   fun hirr x hx => hirr (f x) ((h.2.2 x x).mp hx)⟩
theorem causal_trans_iso {V : Type u} {W : Type v} {precV : V → V → Prop} {precW : W → W → Prop}
    {f : V → W} {g : W → V} (h : CausalIso precV precW f g) :
    (∀ x y z, precV x y → precV y z → precV x z) ↔ (∀ x y z, precW x y → precW y z → precW x z) :=
  ⟨fun htr x y z hxy hyz => by
     have h1 := (h.2.2 (g x) (g y)).mpr (by rwa [h.2.1, h.2.1])
     have h2 := (h.2.2 (g y) (g z)).mpr (by rwa [h.2.1, h.2.1])
     have h3 := (h.2.2 (g x) (g z)).mp (htr _ _ _ h1 h2); rwa [h.2.1, h.2.1] at h3,
   fun htr x y z hxy hyz => (h.2.2 x z).mpr (htr _ _ _ ((h.2.2 x y).mp hxy) ((h.2.2 y z).mp hyz))⟩

end UnlabeledCausalPoset
end QuantumGR
