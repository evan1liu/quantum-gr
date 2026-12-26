import QuantumGR.FieldAlgebra
import QuantumGR.DiscreteReggeGaussBonnet

/-!
# QuantumGR.CosmologyAndCausalSets

Relativistic cosmology and causal set order geometry over any `OrderedField F`:
Friedmann + continuity → exact Raychaudhuri acceleration equation (`a_ddot/a = -(4πG/3)(ρ+3p)+Λ/3`),
de Sitter / SEC / vacuum Λ / LQC bounce corollaries, `CausalSet` partial orders + Alexandrov
intervals, exact 1+1D Minkowski causal set, light-cone equivalence, and Twin Paradox reverse
triangle inequality (`τ₁ + τ₂ ≤ τ₃`, strictly `<` on bent worldlines).
-/

namespace QuantumGR

section CausalSets

/-- Strict partial order representing a causal set `(α, ≺)`. -/
structure CausalSet (α : Type u) where
  prec : α → α → Prop
  irrefl : ∀ x, ¬ prec x x
  trans : ∀ x y z, prec x y → prec y z → prec x z

/-- Asymmetry of causal precedence: `x ≺ y ⟹ ¬(y ≺ x)`. -/
theorem causal_asym {α : Type u} (C : CausalSet α) {x y : α} (h : C.prec x y) : ¬ C.prec y x :=
  fun hyx => C.irrefl x (C.trans x y x h hyx)
/-- Distinctness of causally ordered events: `x ≺ y ⟹ x ≠ y`. -/
theorem causal_ne_of_prec {α : Type u} (C : CausalSet α) {x y : α} (h : C.prec x y) : x ≠ y := by
  intro heq; subst heq; exact C.irrefl x h
/-- Alexandrov open order interval `I(x, y) = {z | x ≺ z ∧ z ≺ y}`. -/
def inAlexandrov {α : Type u} (C : CausalSet α) (x y z : α) : Prop := C.prec x z ∧ C.prec z y
/-- Nested monotonicity of Alexandrov intervals: `x' ≺ x` and `y ≺ y'` imply `I(x, y) ⊆ I(x', y')`. -/
theorem alexandrov_monotone {α : Type u} (C : CausalSet α) {x' x y y' z : α}
    (hx : C.prec x' x) (hy : C.prec y y') (hz : inAlexandrov C x y z) : inAlexandrov C x' y' z :=
  ⟨C.trans x' x z hx hz.1, C.trans z y y' hz.2 hy⟩
/-- Open Alexandrov intervals exclude both endpoints. -/
theorem alexandrov_endpoints_excluded {α : Type u} (C : CausalSet α) (x y : α) :
    ¬ inAlexandrov C x y x ∧ ¬ inAlexandrov C x y y :=
  ⟨fun h => C.irrefl x h.1, fun h => C.irrefl y h.2⟩
/-- If `¬(x ≺ y)`, then the Alexandrov interval `I(x, y)` is empty. -/
theorem alexandrov_empty_of_not_prec {α : Type u} (C : CausalSet α) {x y : α}
    (h : ¬ C.prec x y) : ∀ z, ¬ inAlexandrov C x y z :=
  fun z hz => h (C.trans x z y hz.1 hz.2)

end CausalSets

section CosmologyAndMinkowski

variable {F : Type u} [OrderedField F]

local instance : Std.Associative (α := F) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := F) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := F) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := F) (· * ·) := ⟨mul_comm⟩

/-! ## Part 1: Friedmann-Continuity-Raychaudhuri Cosmology -/

/-- Hubble time-derivative identity from differentiated First Friedmann + continuity:
    `Ḣ = -4π G (ρ + p) + k / a²`. -/
theorem friedmann_hubble_dot_eq (pi G a H H_dot k rho p rho_dot : F) (hH : H ≠ 0)
    (hDiff : (2 : F) * H * H_dot = ((8 : F) * pi * G / (3 : F)) * rho_dot + (2 : F) * k * H / (a * a))
    (hCont : rho_dot = -((3 : F) * H * (rho + p))) :
    H_dot = -((4 : F) * pi * G * (rho + p)) + k / (a * a) := by
  have h3 : (3 : F) ≠ 0 := ofNat_ne_zero (n := 3) (by decide)
  apply mul_left_cancel (mul_ne_zero two_ne_zero hH)
  rw [hDiff, hCont, left_distrib ((2 : F) * H)]; congr 1
  · rw [mul_neg, mul_neg]; congr 1
    rw [show ((8 : F) * pi * G / 3) * (3 * H * (rho + p)) = (((8 : F) * pi * G / 3) * 3) * (H * (rho + p)) by ac_rfl,
        div_mul_cancel _ h3, show (8 : F) = (2 : F) * 4 from ofNat_mul 2 4]; ac_rfl
  · rw [mul_div_assoc]; congr 1; ac_rfl

/-- Exact Second Friedmann (Raychaudhuri Acceleration) Equation:
    `a_ddot / a = -(4π G / 3)(ρ + 3p) + Λ / 3`. -/
theorem friedmann_continuity_implies_raychaudhuri
    (pi G a H H_dot a_ddot k Lambda rho p rho_dot : F) (hH : H ≠ 0)
    (hHdot : H_dot = a_ddot / a - H * H)
    (hF1 : H * H = ((8 : F) * pi * G / (3 : F)) * rho + Lambda / (3 : F) - k / (a * a))
    (hDiff : (2 : F) * H * H_dot = ((8 : F) * pi * G / (3 : F)) * rho_dot + (2 : F) * k * H / (a * a))
    (hCont : rho_dot = -((3 : F) * H * (rho + p))) :
    a_ddot / a = -(((4 : F) * pi * G / (3 : F)) * (rho + (3 : F) * p)) + Lambda / (3 : F) := by
  have h3 : (3 : F) ≠ 0 := ofNat_ne_zero (n := 3) (by decide)
  have h12 : (4 : F) * 3 = 12 := (ofNat_mul 4 3).symm
  have hck : ∀ A B C : F, (A + C) + (B - C) = A + B := fun A B C => by
    rw [sub_eq_add_neg, show A + C + (B + -C) = A + B + (C + -C) by ac_rfl, add_right_neg, add_zero]
  rw [show a_ddot / a = H_dot + H * H by rw [hHdot, sub_add_cancel],
      friedmann_hubble_dot_eq pi G a H H_dot k rho p rho_dot hH hDiff hCont, hF1, hck, ← add_assoc]
  congr 1; apply mul_right_cancel h3; rw [right_distrib, neg_mul, neg_mul]
  rw [show (4 : F) * pi * G * (rho + p) * 3 = (12 : F) * pi * G * rho + (12 : F) * pi * G * p by
        rw [show (4 : F) * pi * G * (rho + p) * 3 = ((12 : F) * pi * G) * (rho + p) by rw [← h12]; ac_rfl, left_distrib],
      show ((8 : F) * pi * G / 3) * rho * 3 = (8 : F) * pi * G * rho by
        rw [show ((8 : F) * pi * G / 3) * rho * 3 = (((8 : F) * pi * G / 3) * 3) * rho by ac_rfl, div_mul_cancel _ h3],
      show ((4 : F) * pi * G / 3) * (rho + 3 * p) * 3 = (4 : F) * pi * G * rho + (12 : F) * pi * G * p by
        rw [show ((4 : F) * pi * G / 3) * (rho + 3 * p) * 3 = (((4 : F) * pi * G / 3) * 3) * (rho + 3 * p) by ac_rfl,
            div_mul_cancel _ h3, left_distrib]; congr 1; rw [← h12]; ac_rfl,
      show (12 : F) * pi * G * rho = (8 : F) * pi * G * rho + (4 : F) * pi * G * rho by
        rw [show (12 : F) = (8 : F) + 4 from ofNat_add 8 4, right_distrib, right_distrib, right_distrib], neg_add, neg_add]
  calc -((8 : F) * pi * G * rho) + -((4 : F) * pi * G * rho) + -((12 : F) * pi * G * p) + (8 : F) * pi * G * rho
      = (-((8 : F) * pi * G * rho) + (8 : F) * pi * G * rho) + (-((4 : F) * pi * G * rho) + -((12 : F) * pi * G * p)) := by ac_rfl
    _ = -((4 : F) * pi * G * rho + (12 : F) * pi * G * p) := by rw [add_left_neg, zero_add, neg_add]

/-- de Sitter vacuum (`ρ + p = 0`, `k = 0`): Hubble parameter is strictly constant (`Ḣ = 0`). -/
theorem de_sitter_constant_hubble (pi G a H H_dot rho p rho_dot : F)
    (hH : H ≠ 0) (hvac : rho + p = 0)
    (hDiff : (2 : F) * H * H_dot = ((8 : F) * pi * G / (3 : F)) * rho_dot + (2 : F) * 0 * H / (a * a))
    (hCont : rho_dot = -((3 : F) * H * (rho + p))) : H_dot = 0 := by
  have h := friedmann_hubble_dot_eq pi G a H H_dot 0 rho p rho_dot hH hDiff hCont
  rw [hvac, mul_zero, neg_zero, zero_div, add_zero] at h; exact h

/-- Strong Energy Condition (`ρ + 3p > 0`, `Λ = 0`) forces deceleration (`a_ddot < 0`). -/
theorem sec_implies_deceleration (pi G a a_ddot rho p : F)
    (hpi : 0 < pi) (hG : 0 < G) (ha : 0 < a) (hSEC : 0 < rho + (3 : F) * p)
    (hRay : a_ddot / a = -(((4 : F) * pi * G / (3 : F)) * (rho + (3 : F) * p)) + (0 : F) / (3 : F)) :
    a_ddot < 0 := by
  rw [zero_div, add_zero] at hRay
  have hpos := mul_pos (div_pos (mul_pos (mul_pos (ofNat_pos (n := 4) (by decide)) hpi) hG)
                                (ofNat_pos (n := 3) (by decide))) hSEC
  have hneg : a_ddot / a < 0 := by rw [hRay]; have h := neg_lt_neg hpos; rw [neg_zero] at h; exact h
  have hmul := mul_lt_mul_of_pos_right hneg ha; rw [div_mul_cancel a_ddot (ne_of_gt ha), zero_mul] at hmul; exact hmul

/-- Positive cosmological constant in vacuum (`Λ > 0`, `ρ = p = 0`) drives acceleration (`a_ddot > 0`). -/
theorem cosmological_constant_acceleration (pi G a a_ddot Lambda : F) (ha : 0 < a) (hL : 0 < Lambda)
    (hRay : a_ddot / a = -(((4 : F) * pi * G / (3 : F)) * ((0 : F) + (3 : F) * 0)) + Lambda / (3 : F)) :
    0 < a_ddot := by
  rw [mul_zero, add_zero, mul_zero, neg_zero, zero_add] at hRay
  have hpos : 0 < a_ddot / a := by rw [hRay]; exact div_pos hL (ofNat_pos (n := 3) (by decide))
  have hmul := mul_lt_mul_of_pos_right hpos ha; rw [div_mul_cancel a_ddot (ne_of_gt ha), zero_mul] at hmul; exact hmul

/-- LQC-style quantum bounce: at critical density `ρ = ρ_c ≠ 0`, `H = 0`. -/
theorem lqc_bounce_hubble_zero (pi G H rho rho_c : F) (hrc : rho_c ≠ 0) (hcrit : rho = rho_c)
    (hLQC : H * H = ((8 : F) * pi * G / (3 : F)) * rho * (1 - rho / rho_c)) : H = 0 := by
  rw [hcrit, div_self hrc, sub_self, mul_zero] at hLQC
  rcases mul_eq_zero.mp hLQC with h | h <;> exact h

/-- LQC-style quantum density ceiling: real Hubble rate (`H² ≥ 0`) forces `ρ ≤ ρ_c`. -/
theorem lqc_density_upper_bound (pi G H rho rho_c : F)
    (hpi : 0 < pi) (hG : 0 < G) (hrc : 0 < rho_c) (hrho : 0 < rho)
    (hLQC : H * H = ((8 : F) * pi * G / (3 : F)) * rho * (1 - rho / rho_c)) : rho ≤ rho_c := by
  have hc := mul_pos (div_pos (mul_pos (mul_pos (ofNat_pos (n := 8) (by decide)) hpi) hG)
                              (ofNat_pos (n := 3) (by decide))) hrho
  have h1m : 0 ≤ 1 - rho / rho_c :=
    le_of_mul_le_mul_left (c := ((8 : F) * pi * G / (3 : F)) * rho) (by rw [mul_zero, ← hLQC]; exact sq_nonneg H) hc
  have h := (div_le_iff hrc).mp (sub_nonneg.mp h1m); rw [one_mul] at h; exact h

/-! ## Part 2: Exact 1+1D Minkowski Causal Set & Twin Paradox -/

/-- Exact 1+1D Minkowski chronological precedence in null coordinates `(u = t - x, v = t + x)`. -/
def minkPrec (p q : F × F) : Prop := p.1 - p.2 < q.1 - q.2 ∧ p.1 + p.2 < q.1 + q.2
/-- Squared Lorentzian proper time `τ²(p, q) = (t₂ - t₁)² - (x₂ - x₁)²`. -/
def tau_sq (p q : F × F) : F := (q.1 - p.1) * (q.1 - p.1) - (q.2 - p.2) * (q.2 - p.2)
theorem minkPrec_irrefl (p : F × F) : ¬ minkPrec p p := fun h => lt_irrefl (p.1 - p.2) h.1
theorem minkPrec_trans (p q r : F × F) (h1 : minkPrec p q) (h2 : minkPrec q r) : minkPrec p r :=
  ⟨lt_trans h1.1 h2.1, lt_trans h1.2 h2.2⟩
/-- Exact 1+1D Minkowski spacetime as a `CausalSet (F × F)`. -/
def minkCausalSet (F : Type u) [OrderedField F] : CausalSet (F × F) :=
  ⟨minkPrec, minkPrec_irrefl, minkPrec_trans⟩

private theorem sq_add_pair (u v : F) : (u + v) * (u + v) = (u * u + v * v) + (2 : F) * (u * v) := by
  rw [right_distrib, left_distrib, left_distrib, mul_comm v u,
      show (2 : F) * (u * v) = u * v + u * v by rw [two_eq_one_add_one, right_distrib, one_mul]]; ac_rfl

private theorem mul_nonpos_of_nonpos_of_pos {u v : F} (hu : u ≤ 0) (hv : 0 < v) : u * v ≤ 0 := by
  have h := mul_nonneg (neg_nonneg_of_nonpos hu) (le_of_lt hv)
  rw [neg_mul] at h; have h2 := neg_le_neg h; rw [neg_neg, neg_zero] at h2; exact h2

/-- Null-coordinate factorization: `τ²(p, q) = Δu · Δv`. -/
theorem tau_sq_eq_null_product (p q : F × F) :
    tau_sq p q = ((q.1 - q.2) - (p.1 - p.2)) * ((q.1 + q.2) - (p.1 + p.2)) := by
  unfold tau_sq
  have hu : (q.1 - q.2) - (p.1 - p.2) = (q.1 - p.1) - (q.2 - p.2) := by simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
  have hv : (q.1 + q.2) - (p.1 + p.2) = (q.1 - p.1) + (q.2 - p.2) := by simp only [sub_eq_add_neg, neg_add]; ac_rfl
  symm; rw [hu, hv, sub_mul, left_distrib, left_distrib, mul_comm (q.2 - p.2) (q.1 - p.1)]
  let A := (q.1 - p.1) * (q.1 - p.1); let B := (q.1 - p.1) * (q.2 - p.2); let C := (q.2 - p.2) * (q.2 - p.2)
  change (A + B) - (B + C) = A - C
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, show A + B + (-B + -C) = (A + -C) + (B + -B) by ac_rfl, add_right_neg, add_zero]

/-- Equivalence between `minkPrec` and the future timelike light-cone `(Δx)² < (Δt)² ∧ t₁ < t₂`. -/
theorem minkPrec_iff_lightcone (p q : F × F) :
    minkPrec p q ↔ (q.2 - p.2) * (q.2 - p.2) < (q.1 - p.1) * (q.1 - p.1) ∧ p.1 < q.1 := by
  let du : F := (q.1 - q.2) - (p.1 - p.2); let dv : F := (q.1 + q.2) - (p.1 + p.2)
  have hsum : du + dv = (2 : F) * (q.1 - p.1) := by
    show ((q.1 - q.2) - (p.1 - p.2)) + ((q.1 + q.2) - (p.1 + p.2)) = (2 : F) * (q.1 - p.1)
    rw [two_eq_one_add_one, right_distrib, one_mul]; simp only [sub_eq_add_neg, neg_add, neg_neg]
    rw [show q.1 + -q.2 + (-p.1 + p.2) + (q.1 + q.2 + (-p.1 + -p.2)) =
        (q.1 + -p.1 + (q.1 + -p.1)) + (-q.2 + q.2) + (p.2 + -p.2) by ac_rfl, add_left_neg, add_right_neg, add_zero, add_zero]
  have hprod : tau_sq p q = du * dv := tau_sq_eq_null_product p q
  constructor
  · rintro ⟨hu, hv⟩
    have hdu := sub_pos.mpr hu; have hdv := sub_pos.mpr hv
    refine ⟨sub_pos.mp (by show 0 < tau_sq p q; rw [hprod]; exact mul_pos hdu hdv), ?_⟩
    have h2t : 0 < (2 : F) * (q.1 - p.1) := by rw [← hsum]; exact add_pos hdu hdv
    have h := mul_lt_mul_of_pos_left h2t (inv_pos zero_lt_two)
    rw [mul_zero, ← mul_assoc, inv_mul_cancel two_ne_zero, one_mul] at h; exact sub_pos.mp h
  · rintro ⟨hlc, ht⟩
    have htau : 0 < du * dv := by rw [← hprod]; exact sub_pos.mpr hlc
    have h2t : 0 < du + dv := by rw [hsum]; exact mul_pos zero_lt_two (sub_pos.mpr ht)
    have hdu : 0 < du := lt_of_not_ge fun hle =>
      not_le_of_gt htau (mul_nonpos_of_nonpos_of_pos hle
        (lt_of_not_ge fun hd => not_le_of_gt h2t (by have h := add_le_add hle hd; rw [add_zero] at h; exact h)))
    have hdv : 0 < dv := lt_of_not_ge fun hle =>
      not_le_of_gt htau (by rw [mul_comm]; exact mul_nonpos_of_nonpos_of_pos hle hdu)
    exact ⟨sub_pos.mp hdu, sub_pos.mp hdv⟩

theorem tau_sq_pos_of_minkPrec {p q : F × F} (h : minkPrec p q) : 0 < tau_sq p q := by
  rw [tau_sq_eq_null_product]; exact mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)

private theorem tau_sq_split (p q r : F × F) :
    tau_sq p r = (tau_sq p q + tau_sq q r) +
      (((q.1 - q.2) - (p.1 - p.2)) * ((r.1 + r.2) - (q.1 + q.2)) +
       ((r.1 - r.2) - (q.1 - q.2)) * ((q.1 + q.2) - (p.1 + p.2))) := by
  have hc : ∀ a b c : F, c - a = (b - a) + (c - b) := fun a b c => by
    simp only [sub_eq_add_neg]; rw [show (b + -a) + (c + -b) = (c + -a) + (-b + b) by ac_rfl, add_left_neg, add_zero]
  rw [tau_sq_eq_null_product p r, tau_sq_eq_null_product p q, tau_sq_eq_null_product q r,
      hc (p.1 - p.2) (q.1 - q.2) (r.1 - r.2), hc (p.1 + p.2) (q.1 + q.2) (r.1 + r.2),
      right_distrib, left_distrib, left_distrib]; ac_rfl

/-- Twin Paradox / Superadditivity of Squared Proper Time: `p ≺ q ≺ r ⟹ τ²(p,q) + τ²(q,r) < τ²(p,r)`. -/
theorem mink_twin_paradox_proper_time_sq {p q r : F × F} (hpq : minkPrec p q) (hqr : minkPrec q r) :
    tau_sq p q + tau_sq q r < tau_sq p r := by
  rw [tau_sq_split p q r]
  have hc := add_pos (mul_pos (sub_pos.mpr hpq.1) (sub_pos.mpr hqr.2))
                     (mul_pos (sub_pos.mpr hqr.1) (sub_pos.mpr hpq.2))
  have hlt := add_lt_add_left (tau_sq p q + tau_sq q r) hc; rw [add_zero] at hlt; exact hlt

/-- Full Lorentzian Reverse Triangle Inequality (Twin Paradox): `τ₁ + τ₂ ≤ τ₃`, with strict
    inequality `τ₁ + τ₂ < τ₃` whenever the broken timelike worldline is non-collinear. -/
theorem mink_reverse_triangle_inequality {p q r : F × F} (τ1 τ2 τ3 : F)
    (hpq : minkPrec p q) (hqr : minkPrec q r)
    (_hτ1_nn : 0 ≤ τ1) (_hτ2_nn : 0 ≤ τ2) (hτ3_nn : 0 ≤ τ3)
    (hτ1 : τ1 * τ1 = tau_sq p q) (hτ2 : τ2 * τ2 = tau_sq q r) (hτ3 : τ3 * τ3 = tau_sq p r) :
    τ1 + τ2 ≤ τ3 ∧
    (((q.1 - q.2) - (p.1 - p.2)) * ((r.1 + r.2) - (q.1 + q.2)) ≠
     ((r.1 - r.2) - (q.1 - q.2)) * ((q.1 + q.2) - (p.1 + p.2)) → τ1 + τ2 < τ3) := by
  let X : F := ((q.1 - q.2) - (p.1 - p.2)) * ((r.1 + r.2) - (q.1 + q.2))
  let Y : F := ((r.1 - r.2) - (q.1 - q.2)) * ((q.1 + q.2) - (p.1 + p.2))
  have hcross : 0 < X + Y := add_pos (mul_pos (sub_pos.mpr hpq.1) (sub_pos.mpr hqr.2))
                                     (mul_pos (sub_pos.mpr hqr.1) (sub_pos.mpr hpq.2))
  have hdiff_sq : (X + Y) * (X + Y) - ((2 : F) * (τ1 * τ2)) * ((2 : F) * (τ1 * τ2)) = (X - Y) * (X - Y) := by
    have ht : (τ1 * τ2) * (τ1 * τ2) = X * Y := by
      rw [show (τ1 * τ2) * (τ1 * τ2) = (τ1 * τ1) * (τ2 * τ2) by ac_rfl, hτ1, hτ2,
          tau_sq_eq_null_product p q, tau_sq_eq_null_product q r]; dsimp only [X, Y]; ac_rfl
    have hp4 : ((2 : F) * (τ1 * τ2)) * ((2 : F) * (τ1 * τ2)) = (2 : F) * (X * Y) + (2 : F) * (X * Y) := by
      rw [show ((2 : F) * (τ1 * τ2)) * ((2 : F) * (τ1 * τ2)) = (2 : F) * 2 * ((τ1 * τ2) * (τ1 * τ2)) by ac_rfl,
          ht, two_eq_one_add_one, right_distrib, one_mul, right_distrib]
    have hB : (X - Y) * (X - Y) = X * X + Y * Y - (2 : F) * (X * Y) := by
      rw [sub_eq_add_neg, sq_add_pair X (-Y), neg_mul_neg, mul_neg, mul_neg, ← sub_eq_add_neg]
    rw [hp4, sq_add_pair X Y, hB, sub_eq_add_neg, sub_eq_add_neg, neg_add,
        show X * X + Y * Y + (2 : F) * (X * Y) + (-((2 : F) * (X * Y)) + -((2 : F) * (X * Y))) =
          (X * X + Y * Y + -((2 : F) * (X * Y))) + ((2 : F) * (X * Y) + -((2 : F) * (X * Y))) by ac_rfl,
        add_right_neg, add_zero]
  have hamgm : (2 : F) * (τ1 * τ2) ≤ X + Y := le_of_not_gt fun hgt => by
    have hlt := lt_trans (mul_lt_mul_of_pos_left hgt hcross) (mul_lt_mul_of_pos_right hgt (lt_trans hcross hgt))
    have hge := sq_nonneg (X - Y); rw [← hdiff_sq] at hge; exact not_le_of_gt hlt (sub_nonneg.mp hge)
  have hsq_id : τ3 * τ3 - (τ1 + τ2) * (τ1 + τ2) = (X + Y) - (2 : F) * (τ1 * τ2) := by
    have h3e : τ3 * τ3 = (τ1 * τ1 + τ2 * τ2) + (X + Y) := by rw [hτ3, hτ1, hτ2, tau_sq_split p q r]
    rw [h3e, sq_add_pair τ1 τ2, sub_eq_add_neg, sub_eq_add_neg, neg_add,
        show (τ1 * τ1 + τ2 * τ2) + (X + Y) + (-(τ1 * τ1 + τ2 * τ2) + -((2 : F) * (τ1 * τ2))) =
          ((τ1 * τ1 + τ2 * τ2) + -(τ1 * τ1 + τ2 * τ2)) + (X + Y + -((2 : F) * (τ1 * τ2))) by ac_rfl,
        add_right_neg, zero_add]
  have hle : τ1 + τ2 ≤ τ3 := le_of_not_gt fun hgt =>
    not_le_of_gt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hgt) hτ3_nn)
                                 (mul_lt_mul_of_pos_right hgt (lt_of_le_of_lt hτ3_nn hgt)))
      (sub_nonneg.mp (by rw [hsq_id]; exact sub_nonneg.mpr hamgm))
  refine ⟨hle, fun hne => ⟨hle, fun heq => ?_⟩⟩
  have hEq2 : X + Y = (2 : F) * (τ1 * τ2) := sub_eq_zero_iff.mp (by rw [← hsq_id, heq, sub_self]); rw [hEq2, sub_self] at hdiff_sq
  exact hne (sub_eq_zero_iff.mp (by rcases mul_eq_zero.mp hdiff_sq.symm with h | h <;> exact h))

end CosmologyAndMinkowski
end QuantumGR
