import QuantumGR.FieldAlgebra
import QuantumGR.DiscreteReggeGaussBonnet
import QuantumGR.HorizonThermodynamics

/-!
# QuantumGR.ComputationalSpacetime

Machine-checked foundations for Wave 12 over any `OrderedField F` and arbitrary rewriting
systems (zero `sorry`, zero custom axioms), advancing `QuantumGR` from `500` to **530 theorems**:
1. **'t Hooft Permutation CA Unitarity & Bell-CHSH Classical Obstruction** (8 theorems).
2. **QCA Strict Lieb-Robinson Light-Cone & Clock-Throttling Curved Gravity** (8 theorems).
3. **Rule Rewriting Church-Rosser Confluence & Multiway Obstruction** (7 theorems).
4. **Cosmic Information-Bandwidth Dark Energy & QCA Dispersion Hierarchy** (7 theorems).
-/

namespace QuantumGR

-- ============================================================================
-- 1. 't Hooft Permutation CA Unitarity & Bell-CHSH Classical Obstruction (8)
-- ============================================================================
section PermutationAndQCA

variable {F : Type u} [OrderedField F]

local instance : Std.Associative (α := F) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := F) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := F) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := F) (· * ·) := ⟨mul_comm⟩

private theorem four_eq_two_mul_two : (4 : F) = (2 : F) * (2 : F) := by
  change (Field.ofNat 4 : F) = Field.ofNat 2 * Field.ofNat 2; rw [← ofNat_mul]
private theorem eight_eq_four_mul_two : (8 : F) = (4 : F) * (2 : F) := by
  change (Field.ofNat 8 : F) = Field.ofNat 4 * Field.ofNat 2; rw [← ofNat_mul]
private theorem zero_lt_four : (0 : F) < (4 : F) := by
  rw [four_eq_two_mul_two]; exact mul_pos zero_lt_two zero_lt_two

/-- 't Hooft permutation cellular-automaton operator on finite state-space amplitudes. -/
def permOp {α : Type v} {n : Nat} (π : Fin n → Fin n) (u : Fin n → α) : Fin n → α := fun i => u (π i)
/-- Classical CHSH correlator `S = a₁ b₁ + a₁ b₂ + a₂ b₁ - a₂ b₂`. -/
def chshVal (a1 a2 b1 b2 : F) : F := a1 * b1 + a1 * b2 + a2 * b1 - a2 * b2
/-- Superdeterministic CHSH correlator `S_SD(δ) = 2 + 4 δ`. -/
def sdChsh (δ : F) : F := (2 : F) + (4 : F) * δ

/-- Reversible permutation CA preserves Euclidean inner products `∑ u(π i) v(π i) = ∑ u(i) v(i)`. -/
theorem permOp_inner_preserve {n : Nat} (π π_inv : Fin n → Fin n)
    (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i) (u v : Fin n → F) :
    finSum (fun i => permOp π u i * permOp π v i) = finSum (fun i => u i * v i) :=
  finSum_reindex π π_inv hR hL (fun i => u i * v i)

/-- Reversible permutation CA preserves squared norms `∑ u(π i)² = ∑ u(i)²`. -/
theorem permOp_norm_preserve {n : Nat} (π π_inv : Fin n → Fin n)
    (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i) (u : Fin n → F) :
    finSum (fun i => permOp π u i * permOp π u i) = finSum (fun i => u i * u i) :=
  permOp_inner_preserve π π_inv hL hR u u

/-- Composition of two permutation operators acts as the composed permutation. -/
theorem permOp_comp {α : Type v} {n : Nat} (π₁ π₂ : Fin n → Fin n) (u : Fin n → α) :
    permOp π₁ (permOp π₂ u) = permOp (fun i => π₂ (π₁ i)) u := rfl

/-- Exact CHSH factorization `a₁ b₁ + a₁ b₂ + a₂ b₁ - a₂ b₂ = a₁ (b₁ + b₂) + a₂ (b₁ - b₂)`. -/
theorem chsh_lhv_factor (a1 a2 b1 b2 : F) :
    chshVal a1 a2 b1 b2 = a1 * (b1 + b2) + a2 * (b1 - b2) := by
  unfold chshVal; rw [left_distrib, mul_sub, sub_eq_add_neg, sub_eq_add_neg]; ac_rfl

private theorem chsh_lhv_pm_two {a1 a2 b1 b2 : F}
    (ha1 : a1 = 1 ∨ a1 = -(1 : F)) (ha2 : a2 = 1 ∨ a2 = -(1 : F))
    (hb1 : b1 = 1 ∨ b1 = -(1 : F)) (hb2 : b2 = 1 ∨ b2 = -(1 : F)) :
    chshVal a1 a2 b1 b2 = (2 : F) ∨ chshVal a1 a2 b1 b2 = -(2 : F) := by
  rw [chsh_lhv_factor]
  have h1p1 : (1 : F) + (1 : F) = (2 : F) := two_eq_one_add_one.symm
  have h1m1 : (1 : F) - -(1 : F) = (2 : F) := by rw [sub_eq_add_neg, neg_neg, two_eq_one_add_one]
  have hm1m1 : -(1 : F) + -(1 : F) = -(2 : F) := by rw [← neg_add, two_eq_one_add_one]
  have hm1s1 : -(1 : F) - (1 : F) = -(2 : F) := by rw [sub_eq_add_neg, hm1m1]
  rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl
  · rw [h1p1, sub_self, mul_zero, add_zero]
    rcases ha1 with rfl | rfl; exact Or.inl (one_mul _); exact Or.inr (neg_one_mul _)
  · rw [add_right_neg, mul_zero, zero_add, h1m1]
    rcases ha2 with rfl | rfl; exact Or.inl (one_mul _); exact Or.inr (neg_one_mul _)
  · rw [add_left_neg, mul_zero, zero_add, hm1s1]
    rcases ha2 with rfl | rfl; exact Or.inr (one_mul _); left; rw [neg_one_mul, neg_neg]
  · rw [hm1m1, sub_self, mul_zero, add_zero]
    rcases ha1 with rfl | rfl; exact Or.inr (one_mul _); left; rw [neg_one_mul, neg_neg]

/-- Bell-CHSH classical upper ceiling `S ≤ 2` for every `±1` local hidden-variable assignment. -/
theorem chsh_lhv_upper_bound {a1 a2 b1 b2 : F}
    (ha1 : a1 = 1 ∨ a1 = -(1 : F)) (ha2 : a2 = 1 ∨ a2 = -(1 : F))
    (hb1 : b1 = 1 ∨ b1 = -(1 : F)) (hb2 : b2 = 1 ∨ b2 = -(1 : F)) :
    chshVal a1 a2 b1 b2 ≤ (2 : F) := by
  rcases chsh_lhv_pm_two ha1 ha2 hb1 hb2 with h | h
  · rw [h]; exact le_refl (2 : F)
  · rw [h]; exact le_trans (neg_nonpos_of_nonneg (le_of_lt zero_lt_two)) (le_of_lt zero_lt_two)

/-- Bell-CHSH classical lower floor `-2 ≤ S` for every `±1` local hidden-variable assignment. -/
theorem chsh_lhv_lower_bound {a1 a2 b1 b2 : F}
    (ha1 : a1 = 1 ∨ a1 = -(1 : F)) (ha2 : a2 = 1 ∨ a2 = -(1 : F))
    (hb1 : b1 = 1 ∨ b1 = -(1 : F)) (hb2 : b2 = 1 ∨ b2 = -(1 : F)) :
    -(2 : F) ≤ chshVal a1 a2 b1 b2 := by
  rcases chsh_lhv_pm_two ha1 ha2 hb1 hb2 with h | h
  · rw [h]; exact le_trans (neg_nonpos_of_nonneg (le_of_lt zero_lt_two)) (le_of_lt zero_lt_two)
  · rw [h]; exact le_refl (-(2 : F))

/-- Bell-CHSH squared obstruction `S² ≤ 4` (strictly below quantum Tsirelson's `8`). -/
theorem chsh_lhv_sq_le_four {a1 a2 b1 b2 : F}
    (ha1 : a1 = 1 ∨ a1 = -(1 : F)) (ha2 : a2 = 1 ∨ a2 = -(1 : F))
    (hb1 : b1 = 1 ∨ b1 = -(1 : F)) (hb2 : b2 = 1 ∨ b2 = -(1 : F)) :
    chshVal a1 a2 b1 b2 * chshVal a1 a2 b1 b2 ≤ (4 : F) := by
  rcases chsh_lhv_pm_two ha1 ha2 hb1 hb2 with h | h
  · rw [h, ← four_eq_two_mul_two]; exact le_refl (4 : F)
  · rw [h, neg_mul_neg, ← four_eq_two_mul_two]; exact le_refl (4 : F)

/-- Superdeterministic bias `δ > 0` breaks `S ≤ 2`, satisfies `S_SD(0) = 2`, and satisfies
    the exact Tsirelson threshold `S_SD(δ)² ≥ 8 ↔ (1 + 2 δ)² ≥ 2`. -/
theorem sdChsh_exceeds_classical {δ : F} (hδ : 0 < δ) :
    (2 : F) < sdChsh δ ∧ sdChsh 0 = (2 : F) ∧
      ((8 : F) ≤ sdChsh δ * sdChsh δ ↔
        (2 : F) ≤ ((1 : F) + (2 : F) * δ) * ((1 : F) + (2 : F) * δ)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold sdChsh; have h := add_lt_add_left (2 : F) (mul_pos zero_lt_four hδ); rwa [add_zero] at h
  · unfold sdChsh; rw [mul_zero, add_zero]
  · have hfac : sdChsh δ = (2 : F) * ((1 : F) + (2 : F) * δ) := by
      unfold sdChsh; rw [left_distrib, mul_one, four_eq_two_mul_two]; ac_rfl
    have hsq : sdChsh δ * sdChsh δ =
        (4 : F) * (((1 : F) + (2 : F) * δ) * ((1 : F) + (2 : F) * δ)) := by
      rw [hfac, four_eq_two_mul_two]; ac_rfl
    rw [hsq, eight_eq_four_mul_two]
    exact ⟨fun h => le_of_mul_le_mul_left h zero_lt_four,
           fun h => mul_le_mul_of_nonneg_left h (le_of_lt zero_lt_four)⟩

-- ============================================================================
-- 2. QCA Exact Strict Lieb-Robinson Light-Cone & Clock-Throttling Gravity (8)
-- ============================================================================

/-- Single tick of a 1D nearest-neighbor Quantum Cellular Automaton on `ℤ`. -/
def qcaStep (cL c0 cR : F) (ψ : Int → F) (x : Int) : F :=
  cL * ψ (x + 1) + c0 * ψ x + cR * ψ (x - 1)
/-- `t`-tick iterated evolution of a 1D nearest-neighbor QCA. -/
def qcaIter (cL c0 cR : F) : Nat → (Int → F) → (Int → F)
  | 0, ψ => ψ
  | t + 1, ψ => qcaStep cL c0 cR (qcaIter cL c0 cR t ψ)
/-- Local clock speed `v(Φ) = 1 - Φ` under gravitational load `Φ`. -/
def clockSpeed (Phi : F) : F := (1 : F) - Phi
/-- Nonlinear Shapiro travel-time excess `Δt(Φ) = 1 / (1 - Φ) - 1`. -/
def shapiroExcess (Phi : F) : F := (1 : F) / ((1 : F) - Phi) - (1 : F)

/-- One-tick strict causal horizon: vanishing outside `[x₀ - R, x₀ + R]` expands by at most `1`. -/
theorem qcaStep_zero_outside (cL c0 cR : F) (ψ : Int → F) (x0 R : Int)
    (hψ : ∀ y : Int, (y < x0 - R ∨ x0 + R < y) → ψ y = 0)
    (x : Int) (hx : x < x0 - (R + 1) ∨ x0 + (R + 1) < x) :
    qcaStep cL c0 cR ψ x = 0 := by
  unfold qcaStep
  rw [hψ (x + 1) (by omega), hψ x (by omega), hψ (x - 1) (by omega),
      mul_zero, mul_zero, mul_zero, add_zero, add_zero]

/-- Exact strict Lieb-Robinson light-cone: after `t` ticks, amplitude vanishes outside `[x₀-(R+t), x₀+(R+t)]`. -/
theorem qcaIter_light_cone (cL c0 cR : F) (ψ : Int → F) (x0 R : Int)
    (hψ : ∀ y : Int, (y < x0 - R ∨ x0 + R < y) → ψ y = 0) :
    ∀ (t : Nat) (x : Int), (x < x0 - (R + (t : Int)) ∨ x0 + (R + (t : Int)) < x) →
      qcaIter cL c0 cR t ψ x = 0 := by
  intro t
  induction t with
  | zero => intro x hx; exact hψ x (by omega)
  | succ k ih => intro x hx; exact qcaStep_zero_outside cL c0 cR _ x0 (R + (k : Int)) ih x (by omega)

/-- Point-source causal cone (`R = 0`): after `t` ticks, amplitude vanishes outside `[x₀ - t, x₀ + t]`. -/
theorem qcaIter_point_light_cone (cL c0 cR : F) (ψ : Int → F) (x0 : Int)
    (hψ : ∀ y : Int, y ≠ x0 → ψ y = 0)
    (t : Nat) (x : Int) (hx : x < x0 - (t : Int) ∨ x0 + (t : Int) < x) :
    qcaIter cL c0 cR t ψ x = 0 :=
  qcaIter_light_cone cL c0 cR ψ x0 0 (fun y hy => hψ y (by omega)) t x (by omega)

/-- Zero vacuum state is an exact fixed point of iterated QCA evolution. -/
theorem qcaStep_linear_zero (cL c0 cR : F) (t : Nat) (x : Int) :
    qcaIter cL c0 cR t (fun _ => (0 : F)) x = 0 := by
  induction t generalizing x with
  | zero => rfl
  | succ k ih =>
    show qcaStep cL c0 cR (qcaIter cL c0 cR k (fun _ => 0)) x = 0
    unfold qcaStep; rw [ih, ih, ih, mul_zero, mul_zero, mul_zero, add_zero, add_zero]

/-- Sub-horizon gravitational load `0 < Φ < 1` strictly bounds clock speed `0 < 1 - Φ < 1`. -/
theorem clockGravity_speed_bounds {Phi : F} (h0 : 0 < Phi) (h1 : Phi < 1) :
    0 < clockSpeed Phi ∧ clockSpeed Phi < 1 := by
  unfold clockSpeed
  refine ⟨sub_pos.mpr h1, ?_⟩
  have hneg : -Phi < 0 := by have h := neg_lt_neg h0; rwa [neg_zero] at h
  have h := add_lt_add_left (1 : F) hneg; rwa [add_zero, ← sub_eq_add_neg] at h

/-- Gravitational time dilation strictly exceeds unity (`1 < 1 / (1 - Φ)`) for `0 < Φ < 1`. -/
theorem clockGravity_dilation_gt_one {Phi : F} (h0 : 0 < Phi) (h1 : Phi < 1) :
    (1 : F) < (1 : F) / clockSpeed Phi := by
  have ⟨hs0, hs1⟩ := clockGravity_speed_bounds h0 h1
  have h := one_div_lt_one_div_of_pos hs0 hs1; rwa [div_one] at h

/-- Exact nonlinear Shapiro excess identity `1 / (1 - Φ) - 1 = Φ / (1 - Φ)` for `Φ ≠ 1`. -/
theorem clockGravity_shapiro_excess_exact {Phi : F} (h1 : Phi ≠ 1) :
    shapiroExcess Phi = Phi / ((1 : F) - Phi) := by
  unfold shapiroExcess
  have hne : (1 : F) - Phi ≠ 0 := fun h => h1 (sub_eq_zero_iff.mp h).symm
  apply mul_right_cancel hne
  rw [sub_mul, div_mul_cancel _ hne, div_mul_cancel _ hne, one_mul,
      sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
  calc (1 : F) + (-(1 : F) + Phi) = ((1 : F) + -(1 : F)) + Phi := by ac_rfl
    _ = Phi := by rw [add_right_neg, zero_add]

/-- Nonlinear Shapiro excess strictly exceeds the weak-field Newton estimate (`Φ < Δt(Φ)`). -/
theorem clockGravity_shapiro_gt_newton {Phi : F} (h0 : 0 < Phi) (h1 : Phi < 1) :
    Phi < shapiroExcess Phi := by
  rw [clockGravity_shapiro_excess_exact (ne_of_lt h1)]
  have h := mul_lt_mul_of_pos_left (clockGravity_dilation_gt_one h0 h1) h0
  rwa [mul_one, mul_div_assoc, mul_one] at h

end PermutationAndQCA

-- ============================================================================
-- 3. Rule Rewriting: Church-Rosser Confluence & Multiway Obstruction (7)
-- ============================================================================
section RuleRewritingConfluence

/-- Reflexive-transitive closure of a background-independent rewrite relation `R`. -/
inductive Star {α : Type u} (R : α → α → Prop) : α → α → Prop
  | refl (a : α) : Star R a a
  | head {a b c : α} : R a b → Star R b c → Star R a c

/-- Symmetric reflexive-transitive (zig-zag) conversion relation of `R`. -/
inductive Convert {α : Type u} (R : α → α → Prop) : α → α → Prop
  | refl (a : α) : Convert R a a
  | fwd {a b c : α} : R a b → Convert R b c → Convert R a c
  | bwd {a b c : α} : R b a → Convert R b c → Convert R a c

/-- Common-reduct joinability `a ↓ b`. -/
def Joinable {α : Type u} (R : α → α → Prop) (a b : α) : Prop := ∃ c, Star R a c ∧ Star R b c
/-- One-step local diamond (strong causal invariance) property. -/
def Diamond {α : Type u} (R : α → α → Prop) : Prop := ∀ a b c, R a b → R a c → ∃ d, R b d ∧ R c d
/-- Global confluence (Church-Rosser divergence closure). -/
def Confluent {α : Type u} (R : α → α → Prop) : Prop := ∀ a b c, Star R a b → Star R a c → Joinable R b c
/-- Terminal (irreducible) normal-form state with no outgoing rewrites. -/
def NormalForm {α : Type u} (R : α → α → Prop) (a : α) : Prop := ∀ b, ¬ R a b

/-- Transitivity of multi-step rule rewriting `Star R`. -/
theorem star_trans {α : Type u} {R : α → α → Prop} {a b c : α}
    (hab : Star R a b) (hbc : Star R b c) : Star R a c := by
  induction hab with | refl _ => exact hbc | head h _ ih => exact Star.head h (ih hbc)

/-- Diamond strip lemma: `a → b` and `a →* c` close in `b →* d` and `c → d` under `Diamond R`. -/
theorem diamond_strip {α : Type u} {R : α → α → Prop} (hd : Diamond R)
    {a b c : α} (hab : R a b) (hac : Star R a c) : ∃ d, Star R b d ∧ R c d := by
  induction hac generalizing b with
  | refl _ => exact ⟨b, Star.refl b, hab⟩
  | head h1 _ ih =>
    obtain ⟨e, hbe, hye⟩ := hd _ _ _ hab h1
    obtain ⟨d, hed, hcd⟩ := ih hye; exact ⟨d, Star.head hbe hed, hcd⟩

/-- Wolfram causal invariance theorem: local `Diamond R` implies global `Confluent R`. -/
theorem diamond_implies_confluent {α : Type u} {R : α → α → Prop} (hd : Diamond R) : Confluent R := by
  intro a b c hab hac
  induction hab generalizing c with
  | refl _ => exact ⟨c, hac, Star.refl c⟩
  | head h1 _ ih =>
    obtain ⟨e, hye, hce⟩ := diamond_strip hd h1 hac
    obtain ⟨d, hbd, hed⟩ := ih e hye; exact ⟨d, hbd, Star.head hce hed⟩

/-- A normal form has no nontrivial multi-step reducts (`NormalForm R a → Star R a b → b = a`). -/
theorem normal_form_star_eq {α : Type u} {R : α → α → Prop} {a b : α}
    (hnf : NormalForm R a) (h : Star R a b) : b = a := by
  cases h with | refl _ => rfl | head hstep _ => exact False.elim (hnf _ hstep)

/-- Foliation-independent final state: confluent rewriting yields unique normal forms. -/
theorem confluent_unique_normal_form {α : Type u} {R : α → α → Prop} (hc : Confluent R)
    {a b c : α} (hab : Star R a b) (hac : Star R a c)
    (hnb : NormalForm R b) (hnc : NormalForm R c) : b = c := by
  obtain ⟨d, hbd, hcd⟩ := hc a b c hab hac
  rw [← normal_form_star_eq hnb hbd, ← normal_form_star_eq hnc hcd]

/-- Church-Rosser equivalence: confluent rewriting collapses any zig-zag `Convert R a b` to `Joinable R a b`. -/
theorem confluent_implies_church_rosser {α : Type u} {R : α → α → Prop} (hc : Confluent R)
    {a b : α} (hconv : Convert R a b) : Joinable R a b := by
  induction hconv with
  | refl x => exact ⟨x, Star.refl x, Star.refl x⟩
  | fwd hstep _ ih => obtain ⟨c, hbc, hdc⟩ := ih; exact ⟨c, Star.head hstep hbc, hdc⟩
  | bwd hstep _ ih =>
    obtain ⟨c, hbc, hdc⟩ := ih
    obtain ⟨e, hae, hce⟩ := hc _ _ _ (Star.head hstep (Star.refl _)) hbc
    exact ⟨e, hae, star_trans hdc hce⟩

/-- Classical multiway positive branch weights strictly fail destructive interference (`P = 0`). -/
theorem positive_multiway_no_cancellation {F : Type u} [OrderedField F]
    {w1 w2 : F} (hw1 : 0 < w1) (hw2 : 0 < w2) :
    0 < w1 + w2 ∧ w1 * w1 + w2 * w2 < (w1 + w2) * (w1 + w2) := by
  refine ⟨add_pos hw1 hw2, ?_⟩
  have hexp : (w1 + w2) * (w1 + w2) = (w1 * w1 + w2 * w2) + (w1 * w2 + w1 * w2) := by
    rw [right_distrib, left_distrib, left_distrib, mul_comm w2 w1, add_assoc (w1 * w1),
        ← add_assoc (w1 * w2) (w1 * w2), add_comm (w1 * w2 + w1 * w2) (w2 * w2), ← add_assoc]
  rw [hexp]
  have h := add_lt_add_left (w1 * w1 + w2 * w2) (add_pos (mul_pos hw1 hw2) (mul_pos hw1 hw2))
  rwa [add_zero] at h

end RuleRewritingConfluence

-- ============================================================================
-- 4. Cosmic Information-Bandwidth Dark Energy & QCA Dispersion Hierarchy (7)
-- ============================================================================
section CosmicBandwidthAndDispersion

variable {F : Type u} [OrderedField F]

local instance : Std.Associative (α := F) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := F) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := F) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := F) (· * ·) := ⟨mul_comm⟩

/-- Holographic cosmic horizon bit capacity `N_H = π (L_H / ℓ_P)²`. -/
def horizonBits (piVal L_H l_P : F) : F := piVal * ((L_H / l_P) * (L_H / l_P))
/-- Holographic computational dark-energy density `ρ_DE = 3 c_hol² M_P² / (8 π L_H²)`. -/
def compDE (c_hol piVal M_P L_H : F) : F :=
  ((3 : F) * (c_hol * c_hol) * (M_P * M_P)) / ((8 : F) * piVal * (L_H * L_H))

private theorem ratio_sq_lt_ratio {a b : F} (ha : 0 < a) (hab : a < b) :
    (a / b) * (a / b) < a / b := by
  have hb : 0 < b := lt_trans ha hab
  have hr_lt_one : a / b < 1 := by
    have h := mul_lt_mul_of_pos_right hab (inv_pos hb)
    rwa [← div_eq_mul_inv, mul_inv_cancel (ne_of_gt hb)] at h
  have h := mul_lt_mul_of_pos_left hr_lt_one (div_pos ha hb); rwa [mul_one] at h

/-- Positivity of holographic cosmic horizon bit capacity `N_H > 0`. -/
theorem horizonBits_pos {piVal L_H l_P : F}
    (hpi : 0 < piVal) (hLH : 0 < L_H) (hlP : 0 < l_P) : 0 < horizonBits piVal L_H l_P :=
  mul_pos hpi (mul_pos (div_pos hLH hlP) (div_pos hLH hlP))

/-- Doubling the cosmic horizon radius `L_H` quadruples holographic bit capacity `N_H`. -/
theorem horizonBits_double_horizon (piVal L_H l_P : F) :
    horizonBits piVal ((2 : F) * L_H) l_P = (4 : F) * horizonBits piVal L_H l_P := by
  unfold horizonBits; rw [div_eq_mul_inv, div_eq_mul_inv, four_eq_two_mul_two]; ac_rfl

/-- Positivity of holographic computational dark-energy density `ρ_DE > 0`. -/
theorem compDE_pos {c_hol piVal M_P L_H : F}
    (hc : 0 < c_hol) (hpi : 0 < piVal) (hM : 0 < M_P) (hLH : 0 < L_H) :
    0 < compDE c_hol piVal M_P L_H :=
  div_pos (mul_pos (mul_pos (ofNat_pos (by omega : (3 : Nat) ≠ 0)) (mul_pos hc hc)) (mul_pos hM hM))
    (mul_pos (mul_pos (ofNat_pos (by omega : (8 : Nat) ≠ 0)) hpi) (mul_pos hLH hLH))

/-- Larger cosmic horizon `L₁ < L₂` strictly lowers computational dark energy `ρ_DE(L₂) < ρ_DE(L₁)`. -/
theorem compDE_strict_anti_mono_horizon {c_hol piVal M_P L1 L2 : F}
    (hc : 0 < c_hol) (hpi : 0 < piVal) (hM : 0 < M_P) (hL1 : 0 < L1) (h12 : L1 < L2) :
    compDE c_hol piVal M_P L2 < compDE c_hol piVal M_P L1 := by
  unfold compDE
  have h3 : (0 : F) < (3 : F) := ofNat_pos (by omega : (3 : Nat) ≠ 0)
  have h8pi : 0 < (8 : F) * piVal := mul_pos (ofNat_pos (by omega : (8 : Nat) ≠ 0)) hpi
  have hsq : L1 * L1 < L2 * L2 :=
    lt_trans (mul_lt_mul_of_pos_left h12 hL1) (mul_lt_mul_of_pos_right h12 (lt_trans hL1 h12))
  have hinv := one_div_lt_one_div_of_pos (mul_pos h8pi (mul_pos hL1 hL1)) (mul_lt_mul_of_pos_left hsq h8pi)
  rw [one_div, one_div] at hinv; rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left hinv (mul_pos (mul_pos h3 (mul_pos hc hc)) (mul_pos hM hM))

/-- Exact UV-IR holographic cancellation: `ρ_DE · N_H = 3 c_hol² M_P² / (8 ℓ_P²)` independent of `L_H, π`. -/
theorem compDE_mul_horizonBits_invariant {c_hol piVal M_P L_H l_P : F}
    (hpi : piVal ≠ 0) (hLH : L_H ≠ 0) :
    compDE c_hol piVal M_P L_H * horizonBits piVal L_H l_P =
      ((3 : F) * (c_hol * c_hol) * (M_P * M_P)) / ((8 : F) * (l_P * l_P)) := by
  unfold compDE horizonBits; simp only [div_eq_mul_inv, inv_mul]
  let base := (3 : F) * (c_hol * c_hol) * (M_P * M_P) * (Field.inv (8 : F) * (Field.inv l_P * Field.inv l_P))
  calc (3 : F) * (c_hol * c_hol) * (M_P * M_P) *
          (Field.inv (8 : F) * Field.inv piVal * (Field.inv L_H * Field.inv L_H)) *
          (piVal * (L_H * Field.inv l_P * (L_H * Field.inv l_P)))
      = (piVal * Field.inv piVal) * (L_H * Field.inv L_H) * (L_H * Field.inv L_H) * base := by dsimp [base]; ac_rfl
    _ = base := by rw [mul_inv_cancel hpi, mul_inv_cancel hLH, one_mul, one_mul, one_mul]

/-- Quadratic Lorentz-protected QCA dispersion `(E / E_QG)²` lies strictly below linear `E / E_QG`. -/
theorem qca_quad_lt_linear_dispersion {E E_QG : F} (hE : 0 < E) (hlt : E < E_QG) :
    (E / E_QG) * (E / E_QG) < E / E_QG := ratio_sq_lt_ratio hE hlt

/-- Quadratic Planck strain `(ℓ_P / L_arm)²` lies strictly below linear `ℓ_P / L_arm` (and Hogan jitter). -/
theorem hogan_gt_quadratic_strain {l_P L_arm : F} (hlP : 0 < l_P) (hlt : l_P < L_arm) :
    (l_P / L_arm) * (l_P / L_arm) < l_P / L_arm := ratio_sq_lt_ratio hlP hlt

end CosmicBandwidthAndDispersion

end QuantumGR
