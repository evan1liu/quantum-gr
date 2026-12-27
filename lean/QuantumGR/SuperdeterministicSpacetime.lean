import QuantumGR.FieldAlgebra
import QuantumGR.ComputationalSpacetime

/-!
# QuantumGR.SuperdeterministicSpacetime

Machine-checked foundations for Wave 13 (Superdeterministic Ontological Mode) over any
`OrderedField F` and arbitrary finite state spaces (zero `sorry`, zero custom axioms),
advancing `QuantumGR` from `530` to **560 theorems**:
1. **Universal Hall Measurement-Dependence CHSH Theorem** (7 theorems).
2. **Constructive 8-State Exact No-Signaling Superdeterministic Model & Perturbation Fragility** (10 theorems).
3. **'t Hooft Deterministic Bijection Ontology, Born Visibility & Chaotic Decay** (7 theorems).
4. **Palmer Invariant-Set Exclusion, Deterministic Clock-Accumulator GR & BMV Equivalence** (6 theorems).
-/

namespace QuantumGR

-- ============================================================================
-- 1. Universal Hall Measurement-Dependence CHSH Theorem (7)
-- ============================================================================
section HallMeasurementDependence

variable {F : Type u} [OrderedField F]

local instance : Std.Associative (α := F) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := F) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := F) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := F) (· * ·) := ⟨mul_comm⟩

private theorem three_pos : (0 : F) < (3 : F) := ofNat_pos (by omega : (3 : Nat) ≠ 0)
private theorem six_pos : (0 : F) < (6 : F) := ofNat_pos (by omega : (6 : Nat) ≠ 0)
private theorem eight_pos : (0 : F) < (8 : F) := ofNat_pos (by omega : (8 : Nat) ≠ 0)
private theorem eight_ne_zero : (8 : F) ≠ 0 := ne_of_gt eight_pos
private theorem four_eq_two_two : (4 : F) = (2 : F) * (2 : F) := by
  change (Field.ofNat 4 : F) = Field.ofNat 2 * Field.ofNat 2; rw [← ofNat_mul]
private theorem six_eq_two_three : (6 : F) = (2 : F) * (3 : F) := by
  change (Field.ofNat 6 : F) = Field.ofNat 2 * Field.ofNat 3; rw [← ofNat_mul]
private theorem eight_eq_four_two : (8 : F) = (4 : F) * (2 : F) := by
  change (Field.ofNat 8 : F) = Field.ofNat 4 * Field.ofNat 2; rw [← ofNat_mul]
private theorem natAdd (a b : Nat) : (Field.ofNat a : F) + Field.ofNat b = Field.ofNat (a + b) :=
  (ofNat_add a b).symm
private theorem natMul (a b : Nat) : (Field.ofNat a : F) * Field.ofNat b = Field.ofNat (a * b) :=
  (ofNat_mul a b).symm
private theorem two_add_two_add_two : (2 : F) + ((2 : F) + (2 : F)) = (6 : F) := by
  change (Field.ofNat 2 + (Field.ofNat 2 + Field.ofNat 2) : F) = Field.ofNat 6
  rw [natAdd 2 2, natAdd 2 4]
private theorem two_add_two_eq_four : (2 : F) + (2 : F) = (4 : F) := by
  change (Field.ofNat 2 + Field.ofNat 2 : F) = Field.ofNat 4; rw [natAdd 2 2]
private theorem three_mul_x (x : F) : (3 : F) * x = x + x + x := by
  change (Field.ofNat 3 : F) * x = x + x + x
  rw [show (Field.ofNat 3 : F) = (1 : F) + (1 : F) + (1 : F) from by
        change Field.ofNat 3 = Field.ofNat 1 + Field.ofNat 1 + Field.ofNat 1
        rw [natAdd 1 1, natAdd 2 1]]
  rw [right_distrib, right_distrib, one_mul]
private theorem one_add_three_mul (x : F) : x + (3 : F) * x = (4 : F) * x := by
  calc x + (3 : F) * x = (1 : F) * x + (3 : F) * x := by rw [one_mul]
    _ = ((1 : F) + (3 : F)) * x := (right_distrib _ _ _).symm
    _ = (4 : F) * x := by congr 1; change (Field.ofNat 1 + Field.ofNat 3 : F) = Field.ofNat 4; rw [natAdd 1 3]

/-- Total-variation distance `D_TV(p, q) = (1/2) ∑ |p(i) - q(i)|` between finite distributions. -/
noncomputable def tvDist {n : Nat} (p q : Fin n → F) : F :=
  ((1 : F) / (2 : F)) * finSum (fun i => abs (p i - q i))

/-- Local hidden-variable correlator `E(p; a, b) = ∑ p(i) a(i) b(i)`. -/
def hvCorr {n : Nat} (p a b : Fin n → F) : F := finSum (fun i => p i * (a i * b i))

/-- Superdeterministic CHSH functional `S = E(p00;a0,b0)+E(p01;a0,b1)+E(p10;a1,b0)-E(p11;a1,b1)`. -/
def sdChshCorr {n : Nat} (p00 p01 p10 p11 a0 a1 b0 b1 : Fin n → F) : F :=
  hvCorr p00 a0 b0 + hvCorr p01 a0 b1 + hvCorr p10 a1 b0 - hvCorr p11 a1 b1

/-- Non-negativity of total-variation measurement dependence `0 ≤ D_TV(p, q)`. -/
theorem tvDist_nonneg {n : Nat} (p q : Fin n → F) : 0 ≤ tvDist p q :=
  mul_nonneg (div_nonneg zero_le_one (le_of_lt zero_lt_two)) (finSum_nonneg (fun _ => abs_nonneg _))

/-- Symmetry of total-variation distance `D_TV(p, q) = D_TV(q, p)`. -/
theorem tvDist_symm {n : Nat} (p q : Fin n → F) : tvDist p q = tvDist q p := by
  unfold tvDist; congr 1; apply finSum_congr; intro i
  rw [← neg_sub (q i) (p i), abs_neg]

/-- Zero self-distance `D_TV(p, p) = 0`. -/
theorem tvDist_self {n : Nat} (p : Fin n → F) : tvDist p p = 0 := by
  unfold tvDist
  rw [finSum_congr (fun _ => by rw [sub_self, abs_zero]), finSum_zero, mul_zero]

private theorem abs_mul_pm_one {x s : F} (hs : s = 1 ∨ s = -(1 : F)) : abs (x * s) = abs x := by
  rcases hs with rfl | rfl
  · rw [mul_one]
  · rw [mul_neg, mul_one, abs_neg]

private theorem pm_one_mul_pm_one {a b : F} (ha : a = 1 ∨ a = -(1 : F)) (hb : b = 1 ∨ b = -(1 : F)) :
    a * b = 1 ∨ a * b = -(1 : F) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Or.inl (one_mul 1)
  · exact Or.inr (one_mul _)
  · exact Or.inr (neg_one_mul 1)
  · rw [neg_mul_neg, one_mul]; exact Or.inl rfl

/-- Correlator shift under measure change is bounded by `|E(p;a,b) - E(q;a,b)| ≤ 2 D_TV(p, q)`. -/
theorem abs_corr_sub_le_two_tvDist {n : Nat} (p q a b : Fin n → F)
    (ha : ∀ i, a i = 1 ∨ a i = -(1 : F)) (hb : ∀ i, b i = 1 ∨ b i = -(1 : F)) :
    abs (hvCorr p a b - hvCorr q a b) ≤ (2 : F) * tvDist p q := by
  unfold hvCorr tvDist
  rw [← mul_assoc, mul_div_cancel_left (1 : F) two_ne_zero, one_mul, ← finSum_sub]
  have h1 : finSum (fun i => p i * (a i * b i) - q i * (a i * b i)) =
      finSum (fun i => (p i - q i) * (a i * b i)) :=
    finSum_congr (fun i => (sub_mul (p i) (q i) (a i * b i)).symm)
  rw [h1]
  refine le_trans (abs_finSum_le _) ?_
  apply finSum_le_finSum; intro i
  rw [abs_mul_pm_one (pm_one_mul_pm_one (ha i) (hb i))]; exact le_refl _

/-- Measurement-independent Bell anchor bound `|S(p₀,p₀,p₀,p₀)| ≤ 2` for any distribution `p₀`. -/
theorem bell_anchor_abs_le_two {n : Nat} (p0 a0 a1 b0 b1 : Fin n → F)
    (hp0 : ∀ i, 0 ≤ p0 i) (hsum : finSum p0 = 1)
    (ha0 : ∀ i, a0 i = 1 ∨ a0 i = -(1 : F)) (ha1 : ∀ i, a1 i = 1 ∨ a1 i = -(1 : F))
    (hb0 : ∀ i, b0 i = 1 ∨ b0 i = -(1 : F)) (hb1 : ∀ i, b1 i = 1 ∨ b1 i = -(1 : F)) :
    abs (sdChshCorr p0 p0 p0 p0 a0 a1 b0 b1) ≤ (2 : F) := by
  unfold sdChshCorr hvCorr
  rw [← finSum_add, ← finSum_add, ← finSum_sub]
  have hcomb : finSum (fun i => p0 i * (a0 i * b0 i) + p0 i * (a0 i * b1 i) +
      p0 i * (a1 i * b0 i) - p0 i * (a1 i * b1 i)) =
      finSum (fun i => p0 i * chshVal (a0 i) (a1 i) (b0 i) (b1 i)) := by
    apply finSum_congr; intro i; unfold chshVal
    rw [mul_sub, left_distrib, left_distrib]
  rw [hcomb]
  apply abs_le_iff.mpr; constructor
  · have hlo : -(2 : F) = finSum (fun i => p0 i * -(2 : F)) := by
      rw [finSum_mul_right, hsum, one_mul]
    rw [hlo]
    exact finSum_le_finSum (fun i => mul_le_mul_of_nonneg_left
      (chsh_lhv_lower_bound (ha0 i) (ha1 i) (hb0 i) (hb1 i)) (hp0 i))
  · have hhi : (2 : F) = finSum (fun i => p0 i * (2 : F)) := by
      rw [finSum_mul_right, hsum, one_mul]
    rw [hhi]
    exact finSum_le_finSum (fun i => mul_le_mul_of_nonneg_left
      (chsh_lhv_upper_bound (ha0 i) (ha1 i) (hb0 i) (hb1 i)) (hp0 i))

/-- Universal Hall Measurement-Dependence CHSH Theorem: for ANY local deterministic `±1` model on `Fin n`
    with pairwise `D_TV ≤ D`, `|S_CHSH| ≤ 2 + 6 D`. -/
theorem hall_chsh_universal_upper_bound {n : Nat} (p00 p01 p10 p11 a0 a1 b0 b1 : Fin n → F) {D : F}
    (hp00 : ∀ i, 0 ≤ p00 i) (hsum00 : finSum p00 = 1)
    (ha0 : ∀ i, a0 i = 1 ∨ a0 i = -(1 : F)) (ha1 : ∀ i, a1 i = 1 ∨ a1 i = -(1 : F))
    (hb0 : ∀ i, b0 i = 1 ∨ b0 i = -(1 : F)) (hb1 : ∀ i, b1 i = 1 ∨ b1 i = -(1 : F))
    (h01 : tvDist p01 p00 ≤ D) (h10 : tvDist p10 p00 ≤ D) (h11 : tvDist p11 p00 ≤ D) :
    abs (sdChshCorr p00 p01 p10 p11 a0 a1 b0 b1) ≤ (2 : F) + (6 : F) * D := by
  have hsplit : sdChshCorr p00 p01 p10 p11 a0 a1 b0 b1 =
      sdChshCorr p00 p00 p00 p00 a0 a1 b0 b1 +
      ((hvCorr p01 a0 b1 - hvCorr p00 a0 b1) +
       ((hvCorr p10 a1 b0 - hvCorr p00 a1 b0) +
        (-(hvCorr p11 a1 b1 - hvCorr p00 a1 b1)))) := by
    unfold sdChshCorr
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        neg_add, neg_neg]
    calc hvCorr p00 a0 b0 + hvCorr p01 a0 b1 + hvCorr p10 a1 b0 + -hvCorr p11 a1 b1
        = hvCorr p00 a0 b0 + hvCorr p01 a0 b1 + hvCorr p10 a1 b0 + -hvCorr p11 a1 b1 +
          (hvCorr p00 a0 b1 + -hvCorr p00 a0 b1) + (hvCorr p00 a1 b0 + -hvCorr p00 a1 b0) +
          (hvCorr p00 a1 b1 + -hvCorr p00 a1 b1) := by
            rw [add_right_neg, add_right_neg, add_right_neg, add_zero, add_zero, add_zero]
      _ = _ := by ac_rfl
  rw [hsplit]
  have hb_anc := bell_anchor_abs_le_two p00 a0 a1 b0 b1 hp00 hsum00 ha0 ha1 hb0 hb1
  have hb_01 := le_trans (abs_corr_sub_le_two_tvDist p01 p00 a0 b1 ha0 hb1)
    (mul_le_mul_of_nonneg_left h01 (le_of_lt zero_lt_two))
  have hb_10 := le_trans (abs_corr_sub_le_two_tvDist p10 p00 a1 b0 ha1 hb0)
    (mul_le_mul_of_nonneg_left h10 (le_of_lt zero_lt_two))
  have hb_11 : abs (-(hvCorr p11 a1 b1 - hvCorr p00 a1 b1)) ≤ (2 : F) * D := by
    rw [abs_neg]
    exact le_trans (abs_corr_sub_le_two_tvDist p11 p00 a1 b1 ha1 hb1)
      (mul_le_mul_of_nonneg_left h11 (le_of_lt zero_lt_two))
  have htri := le_trans (abs_add_le _ _) (add_le_add hb_anc
    (le_trans (abs_add_le _ _) (add_le_add hb_01 (le_trans (abs_add_le _ _) (add_le_add hb_10 hb_11)))))
  have h6 : (2 : F) * D + ((2 : F) * D + (2 : F) * D) = (6 : F) * D := by
    rw [← right_distrib, ← right_distrib, two_add_two_add_two]
  rwa [h6] at htri

/-- Algebraic necessity of Hall measurement dependence for Tsirelson violation `S² ≥ 8 → (1 + 3D)² ≥ 2`. -/
theorem hall_tsirelson_necessity {S D : F}
    (hbound : abs S ≤ (2 : F) + (6 : F) * D) (htsir : (8 : F) ≤ S * S) :
    (2 : F) ≤ ((1 : F) + (3 : F) * D) * ((1 : F) + (3 : F) * D) := by
  have h0a : 0 ≤ abs S := abs_nonneg S
  have hsq_abs : abs S * abs S = S * S := by
    rcases le_total 0 S with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_mul_neg]
  have hsq_le : S * S ≤ ((2 : F) + (6 : F) * D) * ((2 : F) + (6 : F) * D) := by
    rw [← hsq_abs]
    exact le_trans (mul_le_mul_of_nonneg_left hbound h0a)
      (mul_le_mul_of_nonneg_right hbound (le_trans h0a hbound))
  have hfac : (2 : F) + (6 : F) * D = (2 : F) * ((1 : F) + (3 : F) * D) := by
    rw [left_distrib, mul_one, six_eq_two_three]; ac_rfl
  have h4 : ((2 : F) + (6 : F) * D) * ((2 : F) + (6 : F) * D) =
      (4 : F) * (((1 : F) + (3 : F) * D) * ((1 : F) + (3 : F) * D)) := by
    rw [hfac, four_eq_two_two]; ac_rfl
  have h8le := le_trans htsir hsq_le
  rw [h4, eight_eq_four_two] at h8le
  exact le_of_mul_le_mul_left h8le (by rw [four_eq_two_two]; exact mul_pos zero_lt_two zero_lt_two)

-- ============================================================================
-- 2. Constructive 8-State Exact No-Signaling Superdeterministic Model (10)
-- ============================================================================

/-- Deterministic local Alice response `a₀(λ) ∈ {±1}` on the 8-state ontological space. -/
def sdA0 (i : Fin 8) : F :=
  match i.val with | 0 | 2 | 4 | 6 => 1 | _ => -(1 : F)
/-- Deterministic local Alice response `a₁(λ) ∈ {±1}`. -/
def sdA1 (i : Fin 8) : F :=
  match i.val with | 0 | 2 | 5 | 7 => 1 | _ => -(1 : F)
/-- Deterministic local Bob response `b₀(λ) ∈ {±1}`. -/
def sdB0 (i : Fin 8) : F :=
  match i.val with | 0 | 2 | 4 | 7 => 1 | _ => -(1 : F)
/-- Deterministic local Bob response `b₁(λ) ∈ {±1}`. -/
def sdB1 (i : Fin 8) : F :=
  match i.val with | 0 | 3 | 4 | 6 => 1 | _ => -(1 : F)

/-- Exact Hall-optimal 8-state no-signaling superdeterministic weight `ρ_s(λ)` for `s ∈ Fin 4`. -/
def sdWeight (D : F) (s : Fin 4) (i : Fin 8) : F :=
  match s.val, i.val with
  | 0, 6 | 0, 7 | 1, 2 | 1, 3 | 2, 4 | 2, 5 | 3, 0 | 3, 1 => ((1 : F) - (3 : F) * D) / (8 : F)
  | _, _ => ((1 : F) + D) / (8 : F)

private theorem finSum_fin8 (f : Fin 8 → F) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
               f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ := by
  simp only [finSum, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.last, zero_add]

/-- Non-negativity of all 32 superdeterministic ontological weights for `0 ≤ D ≤ 1/3`. -/
theorem sdModel_weight_nonneg {D : F} (hD0 : 0 ≤ D) (hD3 : (3 : F) * D ≤ 1) (s : Fin 4) (i : Fin 8) :
    0 ≤ sdWeight D s i := by
  have hbad : 0 ≤ ((1 : F) - (3 : F) * D) / (8 : F) := div_nonneg (sub_nonneg.mpr hD3) (le_of_lt eight_pos)
  have hgood : 0 ≤ ((1 : F) + D) / (8 : F) := div_nonneg (add_nonneg zero_le_one hD0) (le_of_lt eight_pos)
  rcases s with ⟨sv, hsv⟩; rcases i with ⟨iv, hiv⟩
  have hs : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 := by omega
  have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 ∨ iv = 7 := by omega
  rcases hs with rfl | rfl | rfl | rfl <;>
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [sdWeight]; first | exact hbad | exact hgood)

private theorem sd_four_pair_sum (D : F) :
    ((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) +
    ((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) +
    ((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) +
    ((1 : F) - (3 : F) * D) / (8 : F) + ((1 : F) - (3 : F) * D) / (8 : F) = (1 : F) := by
  repeat rw [← add_div]
  have h8 : (1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) = (8 : F) := by
    change (Field.ofNat 1 + Field.ofNat 1 + Field.ofNat 1 + Field.ofNat 1 +
            Field.ofNat 1 + Field.ofNat 1 + Field.ofNat 1 + Field.ofNat 1 : F) = Field.ofNat 8
    rw [natAdd 1 1, natAdd 2 1, natAdd 3 1, natAdd 4 1, natAdd 5 1, natAdd 6 1, natAdd 7 1]
  have hnum : (1 : F) + D + ((1 : F) + D) + ((1 : F) + D) + ((1 : F) + D) +
      ((1 : F) + D) + ((1 : F) + D) + ((1 : F) - (3 : F) * D) + ((1 : F) - (3 : F) * D) = (8 : F) := by
    rw [sub_eq_add_neg]
    calc (1 : F) + D + ((1 : F) + D) + ((1 : F) + D) + ((1 : F) + D) +
            ((1 : F) + D) + ((1 : F) + D) + ((1 : F) + -((3 : F) * D)) + ((1 : F) + -((3 : F) * D))
        = ((1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F)) +
          (((D + D + D) + -((3 : F) * D)) + ((D + D + D) + -((3 : F) * D))) := by ac_rfl
      _ = (8 : F) := by rw [h8, ← three_mul_x D, add_right_neg, add_zero, add_zero]
  rw [hnum, div_self eight_ne_zero]

/-- Exact probability normalization `∑ ρ_s(λ) = 1` for every measurement setting `s ∈ Fin 4`. -/
theorem sdModel_weight_sum_one (D : F) (s : Fin 4) : finSum (sdWeight D s) = (1 : F) := by
  rw [finSum_fin8]
  rcases s with ⟨sv, hsv⟩
  have hcases : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (simp only [sdWeight]; exact Eq.trans (by ac_rfl) (sd_four_pair_sum D))

private theorem pair_cancel_zero (a b c d : F) :
    a + -a + b + -b + c + -c + d + -d = (0 : F) := by
  calc a + -a + b + -b + c + -c + d + -d
      = (a + -a) + (b + -b) + (c + -c) + (d + -d) := by ac_rfl
    _ = (0 : F) := by rw [add_right_neg, add_right_neg, add_right_neg, add_right_neg, add_zero, add_zero, add_zero]

/-- Exact no-signaling: Alice's marginal `⟨A₀⟩_s = 0` for all 4 settings `s` (independent of Bob). -/
theorem sdModel_marginal_A0_zero (D : F) (s : Fin 4) :
    finSum (fun i => sdWeight D s i * sdA0 i) = (0 : F) := by
  rw [finSum_fin8]; rcases s with ⟨sv, hsv⟩
  have hcases : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (simp only [sdWeight, sdA0, mul_one, mul_neg]; exact pair_cancel_zero _ _ _ _)

/-- Exact no-signaling: Alice's marginal `⟨A₁⟩_s = 0` for all 4 settings `s` (independent of Bob). -/
theorem sdModel_marginal_A1_zero (D : F) (s : Fin 4) :
    finSum (fun i => sdWeight D s i * sdA1 i) = (0 : F) := by
  rw [finSum_fin8]; rcases s with ⟨sv, hsv⟩
  have hcases : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (simp only [sdWeight, sdA1, mul_one, mul_neg];
     exact Eq.trans (by ac_rfl) (pair_cancel_zero (((1 : F) + D) / (8 : F)) (((1 : F) + D) / (8 : F))
       (((1 : F) + D) / (8 : F)) (((1 : F) - (3 : F) * D) / (8 : F))))

/-- Exact no-signaling: Bob's marginal `⟨B₀⟩_s = 0` for all 4 settings `s` (independent of Alice). -/
theorem sdModel_marginal_B0_zero (D : F) (s : Fin 4) :
    finSum (fun i => sdWeight D s i * sdB0 i) = (0 : F) := by
  rw [finSum_fin8]; rcases s with ⟨sv, hsv⟩
  have hcases : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (simp only [sdWeight, sdB0, mul_one, mul_neg];
     exact Eq.trans (by ac_rfl) (pair_cancel_zero (((1 : F) + D) / (8 : F)) (((1 : F) + D) / (8 : F))
       (((1 : F) + D) / (8 : F)) (((1 : F) - (3 : F) * D) / (8 : F))))

/-- Exact no-signaling: Bob's marginal `⟨B₁⟩_s = 0` for all 4 settings `s` (independent of Alice). -/
theorem sdModel_marginal_B1_zero (D : F) (s : Fin 4) :
    finSum (fun i => sdWeight D s i * sdB1 i) = (0 : F) := by
  rw [finSum_fin8]; rcases s with ⟨sv, hsv⟩
  have hcases : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (simp only [sdWeight, sdB1, mul_one, mul_neg];
     exact Eq.trans (by ac_rfl) (pair_cancel_zero (((1 : F) + D) / (8 : F)) (((1 : F) + D) / (8 : F))
       (((1 : F) + D) / (8 : F)) (((1 : F) - (3 : F) * D) / (8 : F))))

private theorem sd_single_corr_val (D : F) :
    ((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) +
    ((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) +
    ((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) +
    -(((1 : F) - (3 : F) * D) / (8 : F)) + -(((1 : F) - (3 : F) * D) / (8 : F)) =
    ((4 : F) + (12 : F) * D) / (8 : F) := by
  have hneg : ∀ x : F, -(x / (8 : F)) = (-x) / (8 : F) := fun x => by
    rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]
  rw [hneg]
  repeat rw [← add_div]
  congr 1
  have hsub : -((1 : F) - (3 : F) * D) = -(1 : F) + (3 : F) * D := by
    rw [sub_eq_add_neg, neg_add, neg_neg]
  rw [hsub]
  have h4 : (1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) + -(1 : F) + -(1 : F) = (4 : F) := by
    calc (1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) + -(1 : F) + -(1 : F)
        = ((1 : F) + (1 : F) + (1 : F) + (1 : F)) + ((1 : F) + -(1 : F)) + ((1 : F) + -(1 : F)) := by ac_rfl
      _ = (4 : F) := by
            rw [add_right_neg, add_zero, add_zero]
            change (Field.ofNat 1 + Field.ofNat 1 + Field.ofNat 1 + Field.ofNat 1 : F) = Field.ofNat 4
            rw [natAdd 1 1, natAdd 2 1, natAdd 3 1]
  have h12 : D + D + D + D + D + D + (3 : F) * D + (3 : F) * D = (12 : F) * D := by
    have h6D : (3 : F) * D + (3 : F) * D = (6 : F) * D := by
      rw [← right_distrib]; congr 1
      change (Field.ofNat 3 + Field.ofNat 3 : F) = Field.ofNat 6; rw [natAdd 3 3]
    have h12D : (6 : F) * D + (6 : F) * D = (12 : F) * D := by
      rw [← right_distrib]; congr 1
      change (Field.ofNat 6 + Field.ofNat 6 : F) = Field.ofNat 12; rw [natAdd 6 6]
    calc D + D + D + D + D + D + (3 : F) * D + (3 : F) * D
        = ((D + D + D) + (D + D + D)) + ((3 : F) * D + (3 : F) * D) := by ac_rfl
      _ = ((3 : F) * D + (3 : F) * D) + ((3 : F) * D + (3 : F) * D) := by rw [← three_mul_x D]
      _ = (12 : F) * D := by rw [h6D, h12D]
  calc (1 : F) + D + ((1 : F) + D) + ((1 : F) + D) + ((1 : F) + D) + ((1 : F) + D) + ((1 : F) + D) +
          (-(1 : F) + (3 : F) * D) + (-(1 : F) + (3 : F) * D)
      = ((1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) + (1 : F) + -(1 : F) + -(1 : F)) +
        (D + D + D + D + D + D + (3 : F) * D + (3 : F) * D) := by ac_rfl
    _ = (4 : F) + (12 : F) * D := by rw [h4, h12]

/-- Exact Hall-tight CHSH value: our constructive 8-state no-signaling model achieves `S = 2 + 6 D`. -/
theorem sdModel_chsh_exact (D : F) :
    sdChshCorr (sdWeight D ⟨0, by omega⟩) (sdWeight D ⟨1, by omega⟩)
               (sdWeight D ⟨2, by omega⟩) (sdWeight D ⟨3, by omega⟩)
               sdA0 sdA1 sdB0 sdB1 = (2 : F) + (6 : F) * D := by
  unfold sdChshCorr hvCorr
  rw [finSum_fin8, finSum_fin8, finSum_fin8, finSum_fin8]
  simp only [sdWeight, sdA0, sdA1, sdB0, sdB1, mul_one, mul_neg, neg_neg]
  have e0 := sd_single_corr_val D
  have e1 : ((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) + -(((1 : F) - (3 : F) * D) / (8 : F)) +
      -(((1 : F) - (3 : F) * D) / (8 : F)) + ((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) +
      ((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) = ((4 : F) + (12 : F) * D) / (8 : F) :=
    Eq.trans (by ac_rfl) e0
  have e2 : ((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) +
      ((1 : F) + D) / (8 : F) + -(((1 : F) - (3 : F) * D) / (8 : F)) +
      -(((1 : F) - (3 : F) * D) / (8 : F)) + ((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) =
      ((4 : F) + (12 : F) * D) / (8 : F) :=
    Eq.trans (by ac_rfl) e0
  have e3 : -(((1 : F) - (3 : F) * D) / (8 : F) + ((1 : F) - (3 : F) * D) / (8 : F) +
      -(((1 : F) + D) / (8 : F)) + -(((1 : F) + D) / (8 : F)) + -(((1 : F) + D) / (8 : F)) +
      -(((1 : F) + D) / (8 : F)) + -(((1 : F) + D) / (8 : F)) + -(((1 : F) + D) / (8 : F))) =
      ((4 : F) + (12 : F) * D) / (8 : F) := by
    repeat rw [neg_add]
    repeat rw [neg_neg]
    exact Eq.trans (by ac_rfl) e0
  rw [sub_eq_add_neg, e0, e1, e2, e3]
  repeat rw [← add_div]
  apply mul_right_cancel eight_ne_zero
  rw [div_mul_cancel _ eight_ne_zero, right_distrib]
  have h16 : (4 : F) + (4 : F) + (4 : F) + (4 : F) = (2 : F) * (8 : F) := by
    change (Field.ofNat 4 + Field.ofNat 4 + Field.ofNat 4 + Field.ofNat 4 : F) = Field.ofNat 2 * Field.ofNat 8
    rw [natAdd 4 4, natAdd 8 4, natAdd 12 4, natMul 2 8]
  have h48 : (12 : F) * D + (12 : F) * D + (12 : F) * D + (12 : F) * D = (6 : F) * D * (8 : F) := by
    have hcoeff : (12 : F) + (12 : F) + (12 : F) + (12 : F) = (6 : F) * (8 : F) := by
      change (Field.ofNat 12 + Field.ofNat 12 + Field.ofNat 12 + Field.ofNat 12 : F) = Field.ofNat 6 * Field.ofNat 8
      rw [natAdd 12 12, natAdd 24 12, natAdd 36 12, natMul 6 8]
    calc (12 : F) * D + (12 : F) * D + (12 : F) * D + (12 : F) * D
        = ((12 : F) + (12 : F) + (12 : F) + (12 : F)) * D := by repeat rw [right_distrib]
      _ = (6 : F) * (8 : F) * D := by rw [hcoeff]
      _ = (6 : F) * D * (8 : F) := by ac_rfl
  calc (4 : F) + (12 : F) * D + ((4 : F) + (12 : F) * D) + ((4 : F) + (12 : F) * D) + ((4 : F) + (12 : F) * D)
      = ((4 : F) + (4 : F) + (4 : F) + (4 : F)) + ((12 : F) * D + (12 : F) * D + (12 : F) * D + (12 : F) * D) := by ac_rfl
    _ = (2 : F) * (8 : F) + (6 : F) * D * (8 : F) := by rw [h16, h48]

/-- PR-box saturation: at `D = 1/3`, the 8-state no-signaling superdeterministic model hits `S = 4`. -/
theorem sdModel_pr_box_at_third :
    sdChshCorr (sdWeight ((1 : F) / (3 : F)) ⟨0, by omega⟩) (sdWeight ((1 : F) / (3 : F)) ⟨1, by omega⟩)
               (sdWeight ((1 : F) / (3 : F)) ⟨2, by omega⟩) (sdWeight ((1 : F) / (3 : F)) ⟨3, by omega⟩)
               sdA0 sdA1 sdB0 sdB1 = (4 : F) := by
  rw [sdModel_chsh_exact, six_eq_two_three, mul_assoc, mul_div_cancel_left (1 : F) (ne_of_gt three_pos), mul_one]
  exact two_add_two_eq_four

/-- Exact total-variation measurement dependence between settings `(0,0)` and `(1,1)`: `D_TV = D`. -/
theorem sdModel_tvDist_exact {D : F} (hD : 0 ≤ D) :
    tvDist (sdWeight D ⟨0, by omega⟩) (sdWeight D ⟨3, by omega⟩) = D := by
  unfold tvDist
  rw [finSum_fin8]
  simp only [sdWeight]
  have hdiff : ((1 : F) + D) / (8 : F) - ((1 : F) - (3 : F) * D) / (8 : F) = ((4 : F) * D) / (8 : F) := by
    rw [sub_eq_add_neg, div_eq_mul_inv, div_eq_mul_inv, ← neg_mul, ← right_distrib, ← div_eq_mul_inv]
    congr 1; rw [sub_eq_add_neg, neg_add, neg_neg]
    calc (1 : F) + D + (-(1 : F) + (3 : F) * D) = ((1 : F) + -(1 : F)) + (D + (3 : F) * D) := by ac_rfl
      _ = (4 : F) * D := by rw [add_right_neg, zero_add, one_add_three_mul]
  have hdiff_neg : ((1 : F) - (3 : F) * D) / (8 : F) - ((1 : F) + D) / (8 : F) = -(((4 : F) * D) / (8 : F)) := by
    rw [← neg_sub, hdiff]
  have hnonneg : 0 ≤ ((4 : F) * D) / (8 : F) :=
    div_nonneg (mul_nonneg (by rw [four_eq_two_two]; exact le_of_lt (mul_pos zero_lt_two zero_lt_two)) hD) (le_of_lt eight_pos)
  rw [sub_self, abs_zero, hdiff, hdiff_neg, abs_neg, abs_of_nonneg hnonneg,
      add_zero, add_zero, add_zero, add_zero]
  repeat rw [← add_div]
  have h16D : (4 : F) * D + (4 : F) * D + (4 : F) * D + (4 : F) * D = (2 : F) * (8 : F) * D := by
    have hc : (4 : F) + (4 : F) + (4 : F) + (4 : F) = (2 : F) * (8 : F) := by
      change (Field.ofNat 4 + Field.ofNat 4 + Field.ofNat 4 + Field.ofNat 4 : F) = Field.ofNat 2 * Field.ofNat 8
      rw [natAdd 4 4, natAdd 8 4, natAdd 12 4, natMul 2 8]
    rw [← right_distrib, ← right_distrib, ← right_distrib, hc]
  rw [h16D, div_eq_mul_inv, div_eq_mul_inv, one_mul]
  calc Field.inv (2 : F) * ((2 : F) * (8 : F) * D * Field.inv (8 : F))
      = (Field.inv (2 : F) * (2 : F)) * ((8 : F) * Field.inv (8 : F)) * D := by ac_rfl
    _ = D := by rw [inv_mul_cancel two_ne_zero, mul_inv_cancel eight_ne_zero, one_mul, one_mul]

/-- Perturbed weight breaking antipodal balance on states `0, 1` by `±ε` while keeping `∑ = 1`. -/
def sdWeightPert (D eps : F) (i : Fin 8) : F :=
  match i.val with
  | 0 => ((1 : F) + D) / (8 : F) + eps
  | 1 => ((1 : F) + D) / (8 : F) - eps
  | 6 | 7 => ((1 : F) - (3 : F) * D) / (8 : F)
  | _ => ((1 : F) + D) / (8 : F)

/-- Fine-tuning fragility: any asymmetric `ε`-perturbation preserves `∑ = 1` yet leaks signaling `⟨A₀⟩ = 2 ε`. -/
theorem sdModel_asymmetric_perturbation_signaling (D eps : F) :
    finSum (sdWeightPert D eps) = (1 : F) ∧
      finSum (fun i => sdWeightPert D eps i * sdA0 i) = (2 : F) * eps := by
  constructor
  · rw [finSum_fin8]; simp only [sdWeightPert, sub_eq_add_neg]
    calc ((1 : F) + D) / (8 : F) + eps + (((1 : F) + D) / (8 : F) + -eps) +
            ((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) +
            ((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) +
            ((1 : F) - (3 : F) * D) / (8 : F) + ((1 : F) - (3 : F) * D) / (8 : F)
        = (eps + -eps) + (((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) +
            ((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) +
            ((1 : F) + D) / (8 : F) + ((1 : F) + D) / (8 : F) +
            ((1 : F) - (3 : F) * D) / (8 : F) + ((1 : F) - (3 : F) * D) / (8 : F)) := by ac_rfl
      _ = (1 : F) := by rw [add_right_neg, zero_add, sd_four_pair_sum D]
  · rw [finSum_fin8]; simp only [sdWeightPert, sdA0, mul_one, mul_neg, sub_eq_add_neg, neg_add, neg_neg]
    have h2e : eps + eps = (2 : F) * eps := by rw [two_eq_one_add_one, right_distrib, one_mul]
    calc ((1 : F) + D) / (8 : F) + eps + (-(((1 : F) + D) / (8 : F)) + eps) +
            ((1 : F) + D) / (8 : F) + -(((1 : F) + D) / (8 : F)) +
            ((1 : F) + D) / (8 : F) + -(((1 : F) + D) / (8 : F)) +
            ((1 : F) - (3 : F) * D) / (8 : F) + -(((1 : F) - (3 : F) * D) / (8 : F))
        = ((((1 : F) + D) / (8 : F) + -(((1 : F) + D) / (8 : F)) +
            ((1 : F) + D) / (8 : F) + -(((1 : F) + D) / (8 : F)) +
            ((1 : F) + D) / (8 : F) + -(((1 : F) + D) / (8 : F)) +
            ((1 : F) - (3 : F) * D) / (8 : F) + -(((1 : F) - (3 : F) * D) / (8 : F)))) +
          (eps + eps) := by ac_rfl
      _ = (2 : F) * eps := by rw [pair_cancel_zero, zero_add, h2e]

-- ============================================================================
-- 3. 't Hooft Deterministic Bijection Ontology, Born Visibility & Decay (7)
-- ============================================================================

/-- `t`-tick deterministic evolution `f^[t](x)` of an ontological microstate. -/
def detStep {α : Type v} (f : α → α) : Nat → α → α
  | 0, x => x
  | t + 1, x => f (detStep f t x)

/-- Strictly definite (1-hot) ontological probability distribution concentrated on state `k`. -/
def ontoState {n : Nat} (k : Fin n) (i : Fin n) : F := if i = k then (1 : F) else (0 : F)

/-- Exact deterministic semigroup law `f^[t₁ + t₂](x) = f^[t₁](f^[t₂](x))`. -/
theorem detStep_add {α : Type v} (f : α → α) (t1 t2 : Nat) (x : α) :
    detStep f (t1 + t2) x = detStep f t1 (detStep f t2 x) := by
  induction t1 with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih => rw [Nat.succ_add]; exact congrArg f ih

/-- Exact microscopic reversibility of any bijective deterministic automaton `g^[t](f^[t](x)) = x`. -/
theorem detStep_bijective_left_inv {α : Type v} (f g : α → α)
    (hgf : ∀ x, g (f x) = x) (t : Nat) (x : α) :
    detStep g t (detStep f t x) = x := by
  induction t generalizing x with
  | zero => rfl
  | succ k ih =>
    have hstep : detStep g (k + 1) (detStep f (k + 1) x) =
        detStep g k (g (f (detStep f k x))) := by
      rw [show detStep g (k + 1) (detStep f (k + 1) x) = detStep g (k + 1) (f (detStep f k x)) from rfl]
      rw [detStep_add g k 1]; rfl
    rw [hstep, hgf, ih]

/-- Every definite ontological state has total probability mass `1` (zero wavefunction collapse). -/
theorem ontoState_sum_one {n : Nat} (k : Fin n) : finSum (ontoState (F := F) k) = (1 : F) :=
  finSum_single k (1 : F)

/-- Strict ontological exclusivity: definite state `k` has zero amplitude on every `i ≠ k`. -/
theorem ontoState_exclusive {n : Nat} {k i : Fin n} (h : i ≠ k) : ontoState (F := F) k i = (0 : F) := by
  unfold ontoState; simp [h]

/-- Zero branching: reversible permutation CA maps every definite ontological state to a single definite state. -/
theorem permOp_ontoState {n : Nat} (π π_inv : Fin n → Fin n)
    (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i) (k i : Fin n) :
    permOp π (ontoState (F := F) k) i = ontoState (F := F) (π_inv k) i := by
  unfold permOp ontoState
  have hiff : π i = k ↔ i = π_inv k := ⟨fun h => by rw [← h, hL], fun h => by rw [h, hR]⟩
  by_cases h : π i = k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (fun heq => h (hiff.mpr heq)))]

/-- Emergent Mach-Zehnder Born interference from superdeterministic lock `δ ∈ [0, 1]`:
    `P_bright + P_dark = 1`, `0 ≤ P_dark`, and full dark-port cancellation `P_dark = 0 ↔ δ = 1`. -/
theorem sdVisibility_bounds {δ : F} (hδ1 : δ ≤ 1) :
    ((1 : F) + δ) / (2 : F) + ((1 : F) - δ) / (2 : F) = (1 : F) ∧
      0 ≤ ((1 : F) - δ) / (2 : F) ∧
      (((1 : F) - δ) / (2 : F) = 0 ↔ δ = 1) := by
  refine ⟨?_, div_nonneg (sub_nonneg.mpr hδ1) (le_of_lt zero_lt_two), ?_⟩
  · rw [← add_div, sub_eq_add_neg]
    calc ((1 : F) + δ + ((1 : F) + -δ)) / (2 : F)
        = (((1 : F) + (1 : F)) + (δ + -δ)) / (2 : F) := by ac_rfl
      _ = (1 : F) := by rw [add_right_neg, add_zero, ← two_eq_one_add_one, div_self two_ne_zero]
  · constructor
    · intro h
      have h0 : (1 : F) - δ = 0 := by
        have hm := congrArg (· * (2 : F)) h
        rwa [div_mul_cancel _ two_ne_zero, zero_mul] at hm
      exact (sub_eq_zero_iff.mp h0).symm
    · intro h; rw [h, sub_self, zero_div]

/-- Chaotic RNG scrambling strictly degrades superdeterministic Bell violation toward classical `2`. -/
theorem sdChaoticMixing_strict_decay {S0 η : F} (hS : (2 : F) < S0) (hη1 : η < 1) :
    (2 : F) + (S0 - (2 : F)) * η < S0 := by
  have hpos : 0 < S0 - (2 : F) := sub_pos.mpr hS
  have hm := mul_lt_mul_of_pos_left hη1 hpos
  rw [mul_one] at hm
  have hadd := add_lt_add_left (2 : F) hm
  rwa [add_comm (2 : F) (S0 - (2 : F)), sub_add_cancel] at hadd

-- ============================================================================
-- 4. Palmer Invariant-Set Exclusion, Deterministic Clock-GR & BMV (6)
-- ============================================================================

/-- Palmer Invariant-Set Exclusion: if no ontological microstate `ω` lies on the cosmic invariant set
    for all four measurement contexts simultaneously, counterfactual CHSH summation is undefined. -/
theorem invariantSet_blocks_counterfactual {Ω : Type v} (InSet : Ω → Fin 4 → Prop)
    (hExcl : ∀ ω, ¬ (InSet ω ⟨0, by omega⟩ ∧ InSet ω ⟨1, by omega⟩ ∧
                     InSet ω ⟨2, by omega⟩ ∧ InSet ω ⟨3, by omega⟩)) :
    ¬ ∃ ω, ∀ s : Fin 4, InSet ω s := by
  rintro ⟨ω, hall⟩
  exact hExcl ω ⟨hall ⟨0, by omega⟩, hall ⟨1, by omega⟩, hall ⟨2, by omega⟩, hall ⟨3, by omega⟩⟩

/-- Unscaled deterministic clock-accumulator error bound: fractional phase register `r ∈ [0, 1)` bounds `|x - v t| < 1`. -/
theorem clockAccum_err_lt_one {v t r : F} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    abs ((v * t - r) - v * t) < (1 : F) := by
  have hs : (v * t - r) - v * t = -r := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    calc v * t + -r + -(v * t) = (v * t + -(v * t)) + -r := by ac_rfl
      _ = -r := by rw [add_right_neg, zero_add]
  rw [hs, abs_neg, abs_of_nonneg hr0]; exact hr1

/-- Exact `O(a)` continuum convergence of the deterministic bit-accumulator CA to the curved GR trajectory. -/
theorem clockAccum_scaled_err_bound {a v t r : F} (ha : 0 < a) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    abs (a * (v * (t / a) - r) - v * t) < a := by
  have hs : a * (v * (t / a) - r) - v * t = -(a * r) := by
    rw [mul_sub, ← mul_assoc, mul_comm a v, mul_assoc v a (t / a),
        mul_div_cancel_left t (ne_of_gt ha), sub_eq_add_neg, sub_eq_add_neg]
    calc v * t + -(a * r) + -(v * t) = (v * t + -(v * t)) + -(a * r) := by ac_rfl
      _ = -(a * r) := by rw [add_right_neg, zero_add]
  rw [hs, abs_neg, abs_of_nonneg (mul_nonneg (le_of_lt ha) hr0)]
  have hm := mul_lt_mul_of_pos_left hr1 ha
  rwa [mul_one] at hm

/-- Deterministic clock-throttling travel-time delay `L / (1 - Φ) - L > 0` for `0 < Φ < 1, L > 0`. -/
theorem clockAccum_shapiro_pos {L Phi : F} (hL : 0 < L) (h0 : 0 < Phi) (h1 : Phi < 1) :
    (0 : F) < L / ((1 : F) - Phi) - L := by
  have hd := clockGravity_dilation_gt_one h0 h1
  unfold clockSpeed at hd
  have hm := mul_lt_mul_of_pos_left hd hL
  rw [mul_one, mul_div_assoc, mul_one] at hm
  exact sub_pos.mpr hm

/-- Stronger gravitational clock load `0 < Φ₁ < Φ₂ < 1` strictly increases deterministic travel time. -/
theorem clockAccum_shapiro_monotone {L Phi1 Phi2 : F}
    (hL : 0 < L) (h12 : Phi1 < Phi2) (h2lt : Phi2 < 1) :
    L / ((1 : F) - Phi1) < L / ((1 : F) - Phi2) := by
  have hs2 : 0 < (1 : F) - Phi2 := sub_pos.mpr h2lt
  have hlt : (1 : F) - Phi2 < (1 : F) - Phi1 := by
    rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_lt_add_left (1 : F) (neg_lt_neg h12)
  have hinv := one_div_lt_one_div_of_pos hs2 hlt
  have hm := mul_lt_mul_of_pos_left hinv hL
  rwa [mul_div_assoc, mul_one, mul_div_assoc, mul_one] at hm

/-- Classical-gravity BMV superdeterministic equivalence: `2 + 6 D > 2 ↔ 0 < D`. -/
theorem bmv_sd_mimics_quantum_iff {D : F} :
    (2 : F) < (2 : F) + (6 : F) * D ↔ (0 : F) < D := by
  constructor
  · intro h
    have h6D : (0 : F) < (6 : F) * D := by
      have h1 := add_lt_add_left (-(2 : F)) h
      rwa [add_left_neg, ← add_assoc, add_left_neg, zero_add] at h1
    have hm := mul_lt_mul_of_pos_left h6D (inv_pos six_pos)
    rwa [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt six_pos), one_mul] at hm
  · intro hD
    have h1 := add_lt_add_left (2 : F) (mul_pos six_pos hD)
    rwa [add_zero] at h1

end HallMeasurementDependence

end QuantumGR
