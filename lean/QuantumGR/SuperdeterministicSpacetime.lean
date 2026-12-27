import QuantumGR.FieldAlgebra
import QuantumGR.ComputationalSpacetime

/-!
# QuantumGR.SuperdeterministicSpacetime
Wave 13 machine-checked foundations over any `OrderedField F` (30 theorems, zero `sorry`/axioms):
Hall measurement-dependence CHSH bound, constructive 8-state no-signaling model & fragility,
't Hooft deterministic bijection ontology & Born visibility, Palmer exclusion, clock-GR & BMV.
-/

namespace QuantumGR

section HallMeasurementDependence

variable {F : Type u} [OrderedField F]
local instance : Std.Associative (α := F) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := F) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := F) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := F) (· * ·) := ⟨mul_comm⟩

private theorem addN (a b : Nat) : (OfNat.ofNat a : F) + OfNat.ofNat b = OfNat.ofNat (a + b) := (ofNat_add a b).symm
private theorem mulN (a b : Nat) : (OfNat.ofNat a : F) * OfNat.ofNat b = OfNat.ofNat (a * b) := (ofNat_mul a b).symm
private theorem posN (n : Nat) (h : n ≠ 0) : (0 : F) < OfNat.ofNat n := ofNat_pos h
private theorem ne0N (n : Nat) (h : n ≠ 0) : (OfNat.ofNat n : F) ≠ 0 := ofNat_ne_zero h
private theorem three_mul (x : F) : (3 : F) * x = x + x + x := by
  rw [show (3 : F) = (1 : F) + (1 : F) + (1 : F) from rfl, right_distrib, right_distrib, one_mul]
private theorem sub_cancel_left (x y : F) : (x - y) - x = -y := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  calc _ = (x + -x) + -y := by ac_rfl
    _ = -y := by rw [add_right_neg, zero_add]

-- 1. Universal Hall Measurement-Dependence CHSH Theorem (7)
noncomputable def tvDist {n : Nat} (p q : Fin n → F) : F := ((1 : F) / (2 : F)) * finSum (fun i => abs (p i - q i))
def hvCorr {n : Nat} (p a b : Fin n → F) : F := finSum (fun i => p i * (a i * b i))
def sdChshCorr {n : Nat} (p00 p01 p10 p11 a0 a1 b0 b1 : Fin n → F) : F :=
  hvCorr p00 a0 b0 + hvCorr p01 a0 b1 + hvCorr p10 a1 b0 - hvCorr p11 a1 b1

theorem tvDist_nonneg {n : Nat} (p q : Fin n → F) : 0 ≤ tvDist p q :=
  mul_nonneg (div_nonneg zero_le_one (le_of_lt zero_lt_two)) (finSum_nonneg (fun _ => abs_nonneg _))

theorem tvDist_symm {n : Nat} (p q : Fin n → F) : tvDist p q = tvDist q p :=
  congrArg _ (finSum_congr fun i => by rw [← neg_sub (q i) (p i), abs_neg])

theorem tvDist_self {n : Nat} (p : Fin n → F) : tvDist p p = 0 := by
  unfold tvDist; rw [finSum_congr (fun _ => by rw [sub_self, abs_zero]), finSum_zero, mul_zero]

theorem abs_corr_sub_le_two_tvDist {n : Nat} (p q a b : Fin n → F)
    (ha : ∀ i, a i = 1 ∨ a i = -(1 : F)) (hb : ∀ i, b i = 1 ∨ b i = -(1 : F)) :
    abs (hvCorr p a b - hvCorr q a b) ≤ (2 : F) * tvDist p q := by
  unfold hvCorr tvDist
  rw [← mul_assoc, mul_div_cancel_left (1 : F) two_ne_zero, one_mul, ← finSum_sub,
      finSum_congr fun i => (sub_mul (p i) (q i) (a i * b i)).symm]
  refine le_trans (abs_finSum_le _) (finSum_le_finSum fun i => ?_)
  rcases ha i with h1 | h1 <;> rcases hb i with h2 | h2 <;>
    (simp only [h1, h2, mul_one, mul_neg, neg_neg, abs_neg]; exact le_refl _)

theorem bell_anchor_abs_le_two {n : Nat} (p0 a0 a1 b0 b1 : Fin n → F)
    (hp0 : ∀ i, 0 ≤ p0 i) (hsum : finSum p0 = 1)
    (ha0 : ∀ i, a0 i = 1 ∨ a0 i = -(1 : F)) (ha1 : ∀ i, a1 i = 1 ∨ a1 i = -(1 : F))
    (hb0 : ∀ i, b0 i = 1 ∨ b0 i = -(1 : F)) (hb1 : ∀ i, b1 i = 1 ∨ b1 i = -(1 : F)) :
    abs (sdChshCorr p0 p0 p0 p0 a0 a1 b0 b1) ≤ (2 : F) := by
  unfold sdChshCorr hvCorr
  rw [← finSum_add, ← finSum_add, ← finSum_sub,
      finSum_congr (g := fun i => p0 i * chshVal (a0 i) (a1 i) (b0 i) (b1 i)) fun i => by
        unfold chshVal; rw [mul_sub, left_distrib, left_distrib]]
  apply abs_le_iff.mpr; constructor
  · rw [show -(2 : F) = finSum (fun i => p0 i * -(2 : F)) by rw [finSum_mul_right, hsum, one_mul]]
    exact finSum_le_finSum fun i => mul_le_mul_of_nonneg_left (chsh_lhv_lower_bound (ha0 i) (ha1 i) (hb0 i) (hb1 i)) (hp0 i)
  · rw [show (2 : F) = finSum (fun i => p0 i * (2 : F)) by rw [finSum_mul_right, hsum, one_mul]]
    exact finSum_le_finSum fun i => mul_le_mul_of_nonneg_left (chsh_lhv_upper_bound (ha0 i) (ha1 i) (hb0 i) (hb1 i)) (hp0 i)

theorem hall_chsh_universal_upper_bound {n : Nat} (p00 p01 p10 p11 a0 a1 b0 b1 : Fin n → F) {D : F}
    (hp00 : ∀ i, 0 ≤ p00 i) (hsum00 : finSum p00 = 1)
    (ha0 : ∀ i, a0 i = 1 ∨ a0 i = -(1 : F)) (ha1 : ∀ i, a1 i = 1 ∨ a1 i = -(1 : F))
    (hb0 : ∀ i, b0 i = 1 ∨ b0 i = -(1 : F)) (hb1 : ∀ i, b1 i = 1 ∨ b1 i = -(1 : F))
    (h01 : tvDist p01 p00 ≤ D) (h10 : tvDist p10 p00 ≤ D) (h11 : tvDist p11 p00 ≤ D) :
    abs (sdChshCorr p00 p01 p10 p11 a0 a1 b0 b1) ≤ (2 : F) + (6 : F) * D := by
  have hsplit : sdChshCorr p00 p01 p10 p11 a0 a1 b0 b1 =
      sdChshCorr p00 p00 p00 p00 a0 a1 b0 b1 +
      ((hvCorr p01 a0 b1 - hvCorr p00 a0 b1) +
       ((hvCorr p10 a1 b0 - hvCorr p00 a1 b0) + (-(hvCorr p11 a1 b1 - hvCorr p00 a1 b1)))) := by
    unfold sdChshCorr; simp only [sub_eq_add_neg, neg_add, neg_neg]
    calc hvCorr p00 a0 b0 + hvCorr p01 a0 b1 + hvCorr p10 a1 b0 + -hvCorr p11 a1 b1
        = hvCorr p00 a0 b0 + hvCorr p01 a0 b1 + hvCorr p10 a1 b0 + -hvCorr p11 a1 b1 +
          (hvCorr p00 a0 b1 + -hvCorr p00 a0 b1) + (hvCorr p00 a1 b0 + -hvCorr p00 a1 b0) +
          (hvCorr p00 a1 b1 + -hvCorr p00 a1 b1) := by simp only [add_right_neg, add_zero]
      _ = _ := by ac_rfl
  rw [hsplit]
  have step := fun {p a b} ha hb (hD : tvDist p p00 ≤ D) =>
    le_trans (abs_corr_sub_le_two_tvDist p p00 a b ha hb) (mul_le_mul_of_nonneg_left hD (le_of_lt zero_lt_two))
  have htri := le_trans (abs_add_le _ _) (add_le_add
    (bell_anchor_abs_le_two p00 a0 a1 b0 b1 hp00 hsum00 ha0 ha1 hb0 hb1)
    (le_trans (abs_add_le _ _) (add_le_add (step ha0 hb1 h01)
      (le_trans (abs_add_le _ _) (add_le_add (step ha1 hb0 h10) (by rw [abs_neg]; exact step ha1 hb1 h11))))))
  rwa [show (2 : F) * D + ((2 : F) * D + (2 : F) * D) = (6 : F) * D by
    rw [← right_distrib, ← right_distrib, addN 2 2, addN 2 4]] at htri

theorem hall_tsirelson_necessity {S D : F}
    (hbound : abs S ≤ (2 : F) + (6 : F) * D) (htsir : (8 : F) ≤ S * S) :
    (2 : F) ≤ ((1 : F) + (3 : F) * D) * ((1 : F) + (3 : F) * D) := by
  have hsq_abs : abs S * abs S = S * S :=
    Or.elim (le_total 0 S) (fun h => by rw [abs_of_nonneg h]) (fun h => by rw [abs_of_nonpos h, neg_mul_neg])
  have hsq := le_trans htsir (hsq_abs ▸ le_trans (mul_le_mul_of_nonneg_left hbound (abs_nonneg S))
    (mul_le_mul_of_nonneg_right hbound (le_trans (abs_nonneg S) hbound)))
  have hfac : (2 : F) + (6 : F) * D = (2 : F) * ((1 : F) + (3 : F) * D) := by
    rw [left_distrib, mul_one, ← mulN 2 3]; ac_rfl
  rw [hfac, ← mulN 4 2] at hsq
  have h4 : (2 : F) * ((1 : F) + (3 : F) * D) * ((2 : F) * ((1 : F) + (3 : F) * D)) =
      (4 : F) * (((1 : F) + (3 : F) * D) * ((1 : F) + (3 : F) * D)) := by rw [← mulN 2 2]; ac_rfl
  rw [h4] at hsq; exact le_of_mul_le_mul_left hsq (posN 4 (by omega))

-- 2. Constructive 8-State Exact No-Signaling Superdeterministic Model (10)
private def sdG (D : F) : F := ((1 : F) + D) / (8 : F)
private def sdB (D : F) : F := ((1 : F) - (3 : F) * D) / (8 : F)
def sdA0 (i : Fin 8) : F := match i.val with | 0 | 2 | 4 | 6 => 1 | _ => -(1 : F)
def sdA1 (i : Fin 8) : F := match i.val with | 0 | 2 | 5 | 7 => 1 | _ => -(1 : F)
def sdB0 (i : Fin 8) : F := match i.val with | 0 | 2 | 4 | 7 => 1 | _ => -(1 : F)
def sdB1 (i : Fin 8) : F := match i.val with | 0 | 3 | 4 | 6 => 1 | _ => -(1 : F)
def sdWeight (D : F) (s : Fin 4) (i : Fin 8) : F :=
  match s.val, i.val with
  | 0, 6 | 0, 7 | 1, 2 | 1, 3 | 2, 4 | 2, 5 | 3, 0 | 3, 1 => sdB D | _, _ => sdG D
def sdWeightPert (D eps : F) (i : Fin 8) : F :=
  match i.val with | 0 => sdG D + eps | 1 => sdG D - eps | 6 | 7 => sdB D | _ => sdG D

private theorem finSum_fin8 (f : Fin 8 → F) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
               f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ := by
  simp only [finSum, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.last, zero_add]
private theorem fin4_forall {P : Fin 4 → Prop} (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩)
    (h2 : P ⟨2, by omega⟩) (h3 : P ⟨3, by omega⟩) : ∀ s, P s := fun ⟨v, hv⟩ => by
  match v with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
private theorem sd_half_sum (D : F) : sdG D + sdG D + sdG D + sdB D = (4 : F) / (8 : F) := by
  unfold sdG sdB; repeat rw [← add_div]
  congr 1; rw [sub_eq_add_neg]
  calc _ = ((1 : F) + (1 : F) + (1 : F) + (1 : F)) + ((D + D + D) + -((3 : F) * D)) := by ac_rfl
    _ = (4 : F) := by rw [← three_mul D, add_right_neg, add_zero]; rfl
private theorem sd_four_pair_sum (D : F) :
    sdG D + sdG D + sdG D + sdG D + sdG D + sdG D + sdB D + sdB D = (1 : F) := by
  calc _ = (sdG D + sdG D + sdG D + sdB D) + (sdG D + sdG D + sdG D + sdB D) := by ac_rfl
    _ = (4 : F) / (8 : F) + (4 : F) / (8 : F) := by rw [sd_half_sum]
    _ = (1 : F) := by rw [← add_div, addN 4 4, div_self (ne0N 8 (by omega))]
private theorem pair_cancel_zero (a b c d : F) : a + -a + b + -b + c + -c + d + -d = (0 : F) := by
  calc _ = (a + -a) + (b + -b) + (c + -c) + (d + -d) := by ac_rfl
    _ = (0 : F) := by simp only [add_right_neg, add_zero]
private theorem sd_half_corr (D : F) :
    sdG D + sdG D + sdG D + -sdB D = ((2 : F) + (6 : F) * D) / (8 : F) := by
  unfold sdG sdB; rw [div_eq_mul_inv ((1 : F) - (3 : F) * D), ← neg_mul, ← div_eq_mul_inv]
  repeat rw [← add_div]
  congr 1; rw [sub_eq_add_neg, neg_add, neg_neg]
  calc _ = ((1 : F) + (1 : F)) + ((1 : F) + -(1 : F)) + ((D + D + D) + (3 : F) * D) := by ac_rfl
    _ = (2 : F) + (6 : F) * D := by rw [add_right_neg, add_zero, ← three_mul D, ← right_distrib, addN 3 3]; rfl

theorem sdModel_weight_nonneg {D : F} (hD0 : 0 ≤ D) (hD3 : (3 : F) * D ≤ 1) (s : Fin 4) (i : Fin 8) :
    0 ≤ sdWeight D s i := by
  have hb : 0 ≤ sdB D := div_nonneg (sub_nonneg.mpr hD3) (le_of_lt (posN 8 (by omega)))
  have hg : 0 ≤ sdG D := div_nonneg (add_nonneg zero_le_one hD0) (le_of_lt (posN 8 (by omega)))
  unfold sdWeight; split <;> first | exact hb | exact hg

theorem sdModel_weight_sum_one (D : F) (s : Fin 4) : finSum (sdWeight D s) = (1 : F) := by
  revert s; refine fin4_forall ?_ ?_ ?_ ?_ <;>
    (rw [finSum_fin8]; simp only [sdWeight]; exact Eq.trans (by ac_rfl) (sd_four_pair_sum D))

theorem sdModel_marginal_A0_zero (D : F) (s : Fin 4) : finSum (fun i => sdWeight D s i * sdA0 i) = (0 : F) := by
  revert s; refine fin4_forall ?_ ?_ ?_ ?_ <;> (rw [finSum_fin8]; simp only [sdWeight, sdA0, mul_one, mul_neg]; exact Eq.trans (by ac_rfl) (pair_cancel_zero (sdG D) (sdG D) (sdG D) (sdB D)))
theorem sdModel_marginal_A1_zero (D : F) (s : Fin 4) : finSum (fun i => sdWeight D s i * sdA1 i) = (0 : F) := by
  revert s; refine fin4_forall ?_ ?_ ?_ ?_ <;> (rw [finSum_fin8]; simp only [sdWeight, sdA1, mul_one, mul_neg]; exact Eq.trans (by ac_rfl) (pair_cancel_zero (sdG D) (sdG D) (sdG D) (sdB D)))
theorem sdModel_marginal_B0_zero (D : F) (s : Fin 4) : finSum (fun i => sdWeight D s i * sdB0 i) = (0 : F) := by
  revert s; refine fin4_forall ?_ ?_ ?_ ?_ <;> (rw [finSum_fin8]; simp only [sdWeight, sdB0, mul_one, mul_neg]; exact Eq.trans (by ac_rfl) (pair_cancel_zero (sdG D) (sdG D) (sdG D) (sdB D)))
theorem sdModel_marginal_B1_zero (D : F) (s : Fin 4) : finSum (fun i => sdWeight D s i * sdB1 i) = (0 : F) := by
  revert s; refine fin4_forall ?_ ?_ ?_ ?_ <;> (rw [finSum_fin8]; simp only [sdWeight, sdB1, mul_one, mul_neg]; exact Eq.trans (by ac_rfl) (pair_cancel_zero (sdG D) (sdG D) (sdG D) (sdB D)))

theorem sdModel_chsh_exact (D : F) :
    sdChshCorr (sdWeight D ⟨0, by omega⟩) (sdWeight D ⟨1, by omega⟩)
               (sdWeight D ⟨2, by omega⟩) (sdWeight D ⟨3, by omega⟩)
               sdA0 sdA1 sdB0 sdB1 = (2 : F) + (6 : F) * D := by
  unfold sdChshCorr hvCorr; rw [finSum_fin8, finSum_fin8, finSum_fin8, finSum_fin8]
  simp only [sdWeight, sdA0, sdA1, sdB0, sdB1, mul_one, mul_neg, neg_neg, sub_eq_add_neg, neg_add]
  let h := sdG D + sdG D + sdG D + -sdB D
  have h8 : h + h + h + h + h + h + h + h = (2 : F) + (6 : F) * D := by
    have hr : h + h + h + h + h + h + h + h = (8 : F) * h := by
      rw [show (8 : F) = (1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) from rfl]
      repeat rw [right_distrib]; simp only [one_mul]
    rw [hr, show h = ((2 : F) + (6 : F) * D) / (8 : F) from sd_half_corr D, mul_div_cancel_left _ (ne0N 8 (by omega))]
  exact Eq.trans (by dsimp only [h]; ac_rfl) h8

theorem sdModel_pr_box_at_third :
    sdChshCorr (sdWeight ((1 : F) / (3 : F)) ⟨0, by omega⟩) (sdWeight ((1 : F) / (3 : F)) ⟨1, by omega⟩)
               (sdWeight ((1 : F) / (3 : F)) ⟨2, by omega⟩) (sdWeight ((1 : F) / (3 : F)) ⟨3, by omega⟩)
               sdA0 sdA1 sdB0 sdB1 = (4 : F) := by
  rw [sdModel_chsh_exact, ← mulN 2 3, mul_assoc, mul_div_cancel_left (1 : F) (ne0N 3 (by omega)), mul_one, addN 2 2]

theorem sdModel_tvDist_exact {D : F} (hD : 0 ≤ D) :
    tvDist (sdWeight D ⟨0, by omega⟩) (sdWeight D ⟨3, by omega⟩) = D := by
  unfold tvDist; rw [finSum_fin8]; simp only [sdWeight]
  have hdiff : sdG D - sdB D = ((4 : F) * D) / (8 : F) := by
    unfold sdG sdB; rw [← sub_div, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    congr 1; calc _ = ((1 : F) + -(1 : F)) + ((1 : F) + (3 : F)) * D := by rw [right_distrib, one_mul]; ac_rfl
      _ = (4 : F) * D := by rw [add_right_neg, zero_add, addN 1 3]
  have hnn : 0 ≤ ((4 : F) * D) / (8 : F) := div_nonneg (mul_nonneg (le_of_lt (posN 4 (by omega))) hD) (le_of_lt (posN 8 (by omega)))
  rw [sub_self, abs_zero, ← neg_sub (sdG D) (sdB D), hdiff, abs_neg, abs_of_nonneg hnn]
  simp only [add_zero]; repeat rw [← add_div]
  rw [show (4 : F) * D + (4 : F) * D + (4 : F) * D + (4 : F) * D = (2 : F) * (8 : F) * D by
        rw [← right_distrib, ← right_distrib, ← right_distrib, addN 4 4, addN 8 4, addN 12 4, mulN 2 8],
      div_eq_mul_inv, div_eq_mul_inv, one_mul]
  calc Field.inv (2 : F) * ((2 : F) * (8 : F) * D * Field.inv (8 : F))
      = (Field.inv (2 : F) * (2 : F)) * ((8 : F) * Field.inv (8 : F)) * D := by ac_rfl
    _ = D := by rw [inv_mul_cancel two_ne_zero, mul_inv_cancel (ne0N 8 (by omega)), one_mul, one_mul]

theorem sdModel_asymmetric_perturbation_signaling (D eps : F) :
    finSum (sdWeightPert D eps) = (1 : F) ∧ finSum (fun i => sdWeightPert D eps i * sdA0 i) = (2 : F) * eps := by
  constructor
  · rw [finSum_fin8]; simp only [sdWeightPert, sub_eq_add_neg]
    calc _ = (eps + -eps) + (sdG D + sdG D + sdG D + sdG D + sdG D + sdG D + sdB D + sdB D) := by ac_rfl
      _ = (1 : F) := by rw [add_right_neg, zero_add, sd_four_pair_sum D]
  · rw [finSum_fin8]; simp only [sdWeightPert, sdA0, mul_one, mul_neg, sub_eq_add_neg, neg_add, neg_neg]
    calc _ = (sdG D + -sdG D + sdG D + -sdG D + sdG D + -sdG D + sdB D + -sdB D) + (eps + eps) := by ac_rfl
      _ = (2 : F) * eps := by rw [pair_cancel_zero, zero_add, two_eq_one_add_one, right_distrib, one_mul]

-- 3. 't Hooft Deterministic Bijection Ontology, Born Visibility & Decay (7)
def detStep {α : Type v} (f : α → α) : Nat → α → α | 0, x => x | t + 1, x => f (detStep f t x)
def ontoState {n : Nat} (k : Fin n) (i : Fin n) : F := if i = k then (1 : F) else (0 : F)

theorem detStep_add {α : Type v} (f : α → α) (t1 t2 : Nat) (x : α) :
    detStep f (t1 + t2) x = detStep f t1 (detStep f t2 x) := by
  induction t1 with | zero => rw [Nat.zero_add]; rfl | succ k ih => rw [Nat.succ_add]; exact congrArg f ih

theorem detStep_bijective_left_inv {α : Type v} (f g : α → α)
    (hgf : ∀ x, g (f x) = x) (t : Nat) (x : α) : detStep g t (detStep f t x) = x := by
  induction t generalizing x with
  | zero => rfl
  | succ k ih => rw [show detStep g (k + 1) (detStep f (k + 1) x) = detStep g k (g (f (detStep f k x))) by
      rw [show detStep g (k + 1) (detStep f (k + 1) x) = detStep g (k + 1) (f (detStep f k x)) from rfl,
          detStep_add g k 1]; rfl, hgf, ih]

theorem ontoState_sum_one {n : Nat} (k : Fin n) : finSum (ontoState (F := F) k) = (1 : F) := finSum_single k (1 : F)
theorem ontoState_exclusive {n : Nat} {k i : Fin n} (h : i ≠ k) : ontoState (F := F) k i = (0 : F) := by unfold ontoState; simp [h]

theorem permOp_ontoState {n : Nat} (π π_inv : Fin n → Fin n)
    (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i) (k i : Fin n) :
    permOp π (ontoState (F := F) k) i = ontoState (F := F) (π_inv k) i := by
  unfold permOp ontoState
  simp only [show π i = k ↔ i = π_inv k from ⟨fun h => by rw [← h, hL], fun h => by rw [h, hR]⟩]

theorem sdVisibility_bounds {δ : F} (hδ1 : δ ≤ 1) :
    ((1 : F) + δ) / (2 : F) + ((1 : F) - δ) / (2 : F) = (1 : F) ∧
      0 ≤ ((1 : F) - δ) / (2 : F) ∧ (((1 : F) - δ) / (2 : F) = 0 ↔ δ = 1) := by
  refine ⟨?_, div_nonneg (sub_nonneg.mpr hδ1) (le_of_lt zero_lt_two), ⟨fun h => ?_, fun h => by rw [h, sub_self, zero_div]⟩⟩
  · rw [← add_div, sub_eq_add_neg]
    calc _ = (((1 : F) + (1 : F)) + (δ + -δ)) / (2 : F) := by ac_rfl
      _ = (1 : F) := by rw [add_right_neg, add_zero, ← two_eq_one_add_one, div_self two_ne_zero]
  · have hm := congrArg (· * (2 : F)) h; rw [div_mul_cancel _ two_ne_zero, zero_mul] at hm
    exact (sub_eq_zero_iff.mp hm).symm

theorem sdChaoticMixing_strict_decay {S0 η : F} (hS : (2 : F) < S0) (hη1 : η < 1) :
    (2 : F) + (S0 - (2 : F)) * η < S0 := by
  have hm := mul_lt_mul_of_pos_left hη1 (sub_pos.mpr hS); rw [mul_one] at hm
  have hadd := add_lt_add_left (2 : F) hm; rwa [add_comm (2 : F) (S0 - (2 : F)), sub_add_cancel] at hadd

-- 4. Palmer Invariant-Set Exclusion, Deterministic Clock-GR & BMV (6)
theorem invariantSet_blocks_counterfactual {Ω : Type v} (InSet : Ω → Fin 4 → Prop)
    (hExcl : ∀ ω, ¬ (InSet ω ⟨0, by omega⟩ ∧ InSet ω ⟨1, by omega⟩ ∧
                     InSet ω ⟨2, by omega⟩ ∧ InSet ω ⟨3, by omega⟩)) :
    ¬ ∃ ω, ∀ s : Fin 4, InSet ω s := by
  rintro ⟨ω, hall⟩; exact hExcl ω ⟨hall _, hall _, hall _, hall _⟩

theorem clockAccum_err_lt_one {v t r : F} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    abs ((v * t - r) - v * t) < (1 : F) := by
  rw [sub_cancel_left, abs_neg, abs_of_nonneg hr0]; exact hr1

theorem clockAccum_scaled_err_bound {a v t r : F} (ha : 0 < a) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    abs (a * (v * (t / a) - r) - v * t) < a := by
  rw [mul_sub, ← mul_assoc, mul_comm a v, mul_assoc v a (t / a), mul_div_cancel_left t (ne_of_gt ha),
      sub_cancel_left, abs_neg, abs_of_nonneg (mul_nonneg (le_of_lt ha) hr0)]
  have hm := mul_lt_mul_of_pos_left hr1 ha; rwa [mul_one] at hm

theorem clockAccum_shapiro_pos {L Phi : F} (hL : 0 < L) (h0 : 0 < Phi) (h1 : Phi < 1) :
    (0 : F) < L / ((1 : F) - Phi) - L := by
  have hd := clockGravity_dilation_gt_one h0 h1; unfold clockSpeed at hd
  have hm := mul_lt_mul_of_pos_left hd hL; rw [mul_one, mul_div_assoc, mul_one] at hm; exact sub_pos.mpr hm

theorem clockAccum_shapiro_monotone {L Phi1 Phi2 : F}
    (hL : 0 < L) (h12 : Phi1 < Phi2) (h2lt : Phi2 < 1) :
    L / ((1 : F) - Phi1) < L / ((1 : F) - Phi2) := by
  have hlt : (1 : F) - Phi2 < (1 : F) - Phi1 := by rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_lt_add_left (1 : F) (neg_lt_neg h12)
  have hm := mul_lt_mul_of_pos_left (one_div_lt_one_div_of_pos (sub_pos.mpr h2lt) hlt) hL
  rwa [mul_div_assoc, mul_one, mul_div_assoc, mul_one] at hm

theorem bmv_sd_mimics_quantum_iff {D : F} : (2 : F) < (2 : F) + (6 : F) * D ↔ (0 : F) < D := by
  have h6 := posN (F := F) 6 (by omega)
  refine ⟨fun h => ?_, fun hD => by have h1 := add_lt_add_left (2 : F) (mul_pos h6 hD); rwa [add_zero] at h1⟩
  have h6D : (0 : F) < (6 : F) * D := by
    have h1 := add_lt_add_left (-(2 : F)) h; rwa [add_left_neg, ← add_assoc, add_left_neg, zero_add] at h1
  have hm := mul_lt_mul_of_pos_left h6D (inv_pos h6)
  rwa [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt h6), one_mul] at hm

end HallMeasurementDependence
end QuantumGR
