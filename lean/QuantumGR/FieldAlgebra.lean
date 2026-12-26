/-!
# QuantumGR.FieldAlgebra

Pure Lean 4 algebraic foundations for the Quantum-to-GR formal verification suite:
* `Field` and `OrderedField` typeclasses with complete elementary arithmetic & order lemmas.
* Explicit concrete rational model `Q` with decidable equality and order, proving non-vacuity.
* Finite sums `finSum` over `Fin n`: linearity, indicator sums, double-sum swapping,
  bijective reindexing, monotonicity, strict non-negativity zero-characterization,
  triangle inequality, and the Cauchy-Schwarz inequality.
-/

namespace QuantumGR

/-- Commutative field over a type `F`, with convention `inv 0 = 0`. -/
class Field (F : Type u) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  add_comm : ∀ a b : F, add a b = add b a
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : F, mul one a = a
  mul_comm : ∀ a b : F, mul a b = mul b a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  inv_zero : inv zero = zero
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one

namespace Field

def ofNat [Field F] : Nat → F
  | 0 => Field.zero
  | 1 => Field.one
  | n + 2 => Field.add (ofNat (n + 1)) Field.one

end Field

instance [Field F] : Add F where
  add := Field.add

instance [Field F] : Neg F where
  neg := Field.neg

instance [Field F] : Sub F where
  sub a b := Field.add a (Field.neg b)

instance [Field F] : Mul F where
  mul := Field.mul

instance [Field F] : Div F where
  div a b := Field.mul a (Field.inv b)

instance [Field F] (n : Nat) : OfNat F n where
  ofNat := Field.ofNat n

section FieldLemmas

variable {F : Type u} [Field F]

theorem add_assoc (a b c : F) : (a + b) + c = a + (b + c) := Field.add_assoc a b c
theorem zero_add (a : F) : (0 : F) + a = a := Field.zero_add a
theorem add_left_neg (a : F) : (-a) + a = 0 := Field.add_left_neg a
theorem add_comm (a b : F) : a + b = b + a := Field.add_comm a b
theorem mul_assoc (a b c : F) : (a * b) * c = a * (b * c) := Field.mul_assoc a b c
theorem one_mul (a : F) : (1 : F) * a = a := Field.one_mul a
theorem mul_comm (a b : F) : a * b = b * a := Field.mul_comm a b
theorem left_distrib (a b c : F) : a * (b + c) = a * b + a * c := Field.left_distrib a b c
theorem zero_ne_one : (0 : F) ≠ 1 := Field.zero_ne_one
theorem one_ne_zero : (1 : F) ≠ 0 := Field.zero_ne_one.symm
theorem inv_zero : Field.inv (0 : F) = 0 := Field.inv_zero
theorem mul_inv_cancel {a : F} (h : a ≠ 0) : a * Field.inv a = 1 := Field.mul_inv_cancel a h

theorem sub_eq_add_neg (a b : F) : a - b = a + (-b) := rfl
theorem div_eq_mul_inv (a b : F) : a / b = a * Field.inv b := rfl

theorem add_zero (a : F) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : F) : a + (-a) = 0 := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : F) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem inv_mul_cancel {a : F} (h : a ≠ 0) : Field.inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel h]

theorem add_left_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : F} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem neg_zero : -(0 : F) = 0 :=
  neg_eq_of_add_eq_zero (add_zero 0)

theorem neg_neg (a : F) : -(-a) = a :=
  neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : F) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
      add_right_neg, add_zero, add_right_neg]

theorem sub_self (a : F) : a - a = 0 := add_right_neg a

theorem sub_zero (a : F) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : F) : (0 : F) - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem neg_sub (a b : F) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem add_sub_cancel (a b : F) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : F) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero]

theorem sub_eq_zero_iff {a b : F} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
    rw [sub_add_cancel, zero_add] at h1
    exact h1
  · intro h; subst h; exact sub_self a

theorem mul_zero (a : F) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : (0 : F) * a = 0 := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : F) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : F) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_one_mul (a : F) : (-1 : F) * a = -a := by
  rw [neg_mul, one_mul]

theorem mul_sub (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : F) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mul_left_cancel {a b c : F} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : Field.inv a * (a * b) = Field.inv a * (a * c) := congrArg (Field.inv a * ·) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel ha, one_mul, one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : F} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact mul_left_cancel hc h

theorem mul_eq_zero {a b : F} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 : a * b = a * 0 := by rw [h, mul_zero]
      exact mul_left_cancel ha h1
  · intro h
    rcases h with rfl | rfl
    · exact zero_mul b
    · exact mul_zero a

theorem mul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem inv_ne_zero {a : F} (ha : a ≠ 0) : Field.inv a ≠ 0 := by
  intro h
  have h1 := mul_inv_cancel ha
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

theorem inv_one : Field.inv (1 : F) = 1 := by
  have h := mul_inv_cancel (one_ne_zero (F := F))
  rw [one_mul] at h
  exact h

theorem inv_inv (a : F) : Field.inv (Field.inv a) = a := by
  by_cases ha : a = 0
  · subst ha; rw [inv_zero, inv_zero]
  · apply mul_left_cancel (inv_ne_zero ha)
    rw [mul_inv_cancel (inv_ne_zero ha), inv_mul_cancel ha]

theorem inv_mul (a b : F) : Field.inv (a * b) = Field.inv a * Field.inv b := by
  by_cases ha : a = 0
  · subst ha; rw [zero_mul, inv_zero, zero_mul]
  · by_cases hb : b = 0
    · subst hb; rw [mul_zero, inv_zero, mul_zero]
    · apply mul_left_cancel (mul_ne_zero ha hb)
      rw [mul_inv_cancel (mul_ne_zero ha hb)]
      rw [mul_assoc, ← mul_assoc b (Field.inv a) (Field.inv b),
          mul_comm b (Field.inv a), mul_assoc (Field.inv a) b (Field.inv b),
          mul_inv_cancel hb, mul_one, mul_inv_cancel ha]

theorem div_self {a : F} (ha : a ≠ 0) : a / a = 1 := mul_inv_cancel ha

theorem div_one (a : F) : a / 1 = a := by
  rw [div_eq_mul_inv, inv_one, mul_one]

theorem zero_div (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

theorem div_mul_cancel (a : F) {b : F} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel (a : F) {b : F} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel hb, mul_one]

theorem mul_div_cancel_left {a : F} (b : F) (ha : a ≠ 0) : a * (b / a) = b := by
  rw [mul_comm, div_mul_cancel b ha]

theorem add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, right_distrib, ← div_eq_mul_inv, ← div_eq_mul_inv]

theorem sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

theorem mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

theorem div_mul_eq_mul_div (a b c : F) : (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (Field.inv b) c, ← mul_assoc]

theorem div_div (a b c : F) : (a / b) / c = a / (b * c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← inv_mul]

theorem inv_div (a b : F) : Field.inv (a / b) = b / a := by
  rw [div_eq_mul_inv, inv_mul, inv_inv, mul_comm, ← div_eq_mul_inv]

theorem one_div (a : F) : (1 : F) / a = Field.inv a := by
  rw [div_eq_mul_inv, one_mul]

theorem two_eq_one_add_one : (2 : F) = 1 + 1 := rfl
theorem ofNat_succ_succ (n : Nat) : (Field.ofNat (n + 2) : F) = Field.ofNat (n + 1) + 1 := rfl
theorem ofNat_add_one (n : Nat) : (Field.ofNat (n + 1) : F) = Field.ofNat n + 1 := by
  cases n with
  | zero => symm; exact zero_add 1
  | succ k => rfl

end FieldLemmas

/-- Linearly ordered field over a type `F`. -/
class OrderedField (F : Type u) extends Field F where
  le : F → F → Prop
  le_refl : ∀ a : F, le a a
  le_trans : ∀ {a b c : F}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : F}, le a b → le b a → a = b
  le_total : ∀ a b : F, le a b ∨ le b a
  add_le_add_left : ∀ {a b : F} (c : F), le a b → le (c + a) (c + b)
  mul_nonneg : ∀ {a b : F}, le 0 a → le 0 b → le 0 (a * b)

instance [OrderedField F] : LE F where
  le := OrderedField.le

instance [OrderedField F] : LT F where
  lt a b := OrderedField.le a b ∧ a ≠ b

section OrderedFieldLemmas

variable {F : Type u} [OrderedField F]

theorem le_refl (a : F) : a ≤ a := OrderedField.le_refl a
theorem le_trans {a b c : F} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := OrderedField.le_trans h1 h2
theorem le_antisymm {a b : F} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := OrderedField.le_antisymm h1 h2
theorem le_total (a b : F) : a ≤ b ∨ b ≤ a := OrderedField.le_total a b
theorem add_le_add_left {a b : F} (c : F) (h : a ≤ b) : c + a ≤ c + b := OrderedField.add_le_add_left c h
theorem mul_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := OrderedField.mul_nonneg ha hb

theorem lt_iff_le_and_ne {a b : F} : a < b ↔ a ≤ b ∧ a ≠ b := Iff.rfl
theorem le_of_lt {a b : F} (h : a < b) : a ≤ b := h.1
theorem ne_of_lt {a b : F} (h : a < b) : a ≠ b := h.2
theorem ne_of_gt {a b : F} (h : a < b) : b ≠ a := h.2.symm
theorem lt_irrefl (a : F) : ¬(a < a) := fun h => h.2 rfl

theorem lt_of_lt_of_le {a b c : F} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  refine ⟨le_trans h1.1 h2, ?_⟩
  intro heq
  subst heq
  exact h1.2 (le_antisymm h1.1 h2)

theorem lt_of_le_of_lt {a b c : F} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  refine ⟨le_trans h1 h2.1, ?_⟩
  intro heq
  subst heq
  exact h2.2 (le_antisymm h2.1 h1)

theorem lt_trans {a b c : F} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 h2.1

theorem not_le_of_gt {a b : F} (h : a < b) : ¬(b ≤ a) := by
  intro hba
  exact h.2 (le_antisymm h.1 hba)

theorem not_lt_of_ge {a b : F} (h : b ≤ a) : ¬(a < b) := by
  intro hab
  exact hab.2 (le_antisymm hab.1 h)

theorem lt_or_ge (a b : F) : a < b ∨ b ≤ a := by
  rcases le_total a b with hab | hba
  · by_cases heq : a = b
    · subst heq; exact Or.inr (le_refl a)
    · exact Or.inl ⟨hab, heq⟩
  · exact Or.inr hba

theorem lt_of_not_ge {a b : F} (h : ¬(b ≤ a)) : a < b := by
  rcases lt_or_ge a b with h1 | h2
  · exact h1
  · exact False.elim (h h2)

theorem le_of_not_gt {a b : F} (h : ¬(b < a)) : a ≤ b := by
  rcases lt_or_ge b a with h1 | h2
  · exact False.elim (h h1)
  · exact h2

theorem lt_trichotomy (a b : F) : a < b ∨ a = b ∨ b < a := by
  rcases lt_or_ge a b with h1 | h2
  · exact Or.inl h1
  · by_cases heq : a = b
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr ⟨h2, Ne.symm heq⟩)

theorem add_le_add_right {a b : F} (c : F) (h : a ≤ b) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left c h

theorem add_le_add {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right c h1) (add_le_add_left b h2)

theorem add_lt_add_left {a b : F} (c : F) (h : a < b) : c + a < c + b := by
  refine ⟨add_le_add_left c h.1, ?_⟩
  intro heq
  exact h.2 (add_left_cancel heq)

theorem add_lt_add_right {a b : F} (c : F) (h : a < b) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_lt_add_left c h

theorem add_lt_add {a b c d : F} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right c h1) (add_lt_add_left b h2)

theorem le_of_add_le_add_left {a b c : F} (h : c + a ≤ c + b) : a ≤ b := by
  have h1 := add_le_add_left (-c) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem le_of_add_le_add_right {a b c : F} (h : a + c ≤ b + c) : a ≤ b := by
  rw [add_comm a c, add_comm b c] at h
  exact le_of_add_le_add_left h

theorem neg_le_neg {a b : F} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left (-a + -b) h
  have l1 : (-a + -b) + a = -b := by
    rw [add_comm (-a) (-b), add_assoc, add_left_neg, add_zero]
  have l2 : (-a + -b) + b = -a := by
    rw [add_assoc, add_left_neg, add_zero]
  rw [l1, l2] at h1
  exact h1

theorem neg_lt_neg {a b : F} (h : a < b) : -b < -a := by
  refine ⟨neg_le_neg h.1, ?_⟩
  intro heq
  have h1 : -(-b) = -(-a) := congrArg Neg.neg heq
  rw [neg_neg, neg_neg] at h1
  exact h.2 h1.symm

theorem neg_nonneg_of_nonpos {a : F} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := neg_le_neg h
  rw [neg_zero] at h1
  exact h1

theorem neg_nonpos_of_nonneg {a : F} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := neg_le_neg h
  rw [neg_zero] at h1
  exact h1

theorem sub_nonneg {a b : F} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right b h
    rw [zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right (-b) h
    rw [add_right_neg, ← sub_eq_add_neg] at h1
    exact h1

theorem sub_pos {a b : F} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    refine ⟨sub_nonneg.mp h.1, ?_⟩
    intro heq
    subst heq
    rw [sub_self] at h
    exact lt_irrefl 0 h
  · intro h
    refine ⟨sub_nonneg.mpr h.1, ?_⟩
    intro heq
    exact h.2 (sub_eq_zero_iff.mp heq.symm).symm

theorem add_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  rw [add_zero] at h
  exact h

theorem add_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := add_lt_add ha hb
  rw [add_zero] at h
  exact h

theorem add_pos_of_pos_of_nonneg {a b : F} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h := lt_of_lt_of_le (add_lt_add_right (0 : F) ha) (add_le_add_left a hb)
  rw [add_zero] at h
  exact h

theorem add_pos_of_nonneg_of_pos {a b : F} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [add_comm]
  exact add_pos_of_pos_of_nonneg hb ha

theorem sq_nonneg (a : F) : 0 ≤ a * a := by
  rcases le_total 0 a with ha | ha
  · exact mul_nonneg ha ha
  · have hna : 0 ≤ -a := neg_nonneg_of_nonpos ha
    have h := mul_nonneg hna hna
    rw [neg_mul_neg] at h
    exact h

theorem sq_pos_of_ne_zero {a : F} (ha : a ≠ 0) : 0 < a * a :=
  ⟨sq_nonneg a, (mul_ne_zero ha ha).symm⟩

theorem zero_le_one : (0 : F) ≤ 1 := by
  have h := sq_nonneg (1 : F)
  rw [one_mul] at h
  exact h

theorem zero_lt_one : (0 : F) < 1 := ⟨zero_le_one, zero_ne_one⟩

theorem zero_lt_two : (0 : F) < 2 := add_pos zero_lt_one zero_lt_one

theorem two_ne_zero : (2 : F) ≠ 0 := ne_of_gt zero_lt_two

theorem ofNat_pos {n : Nat} (hn : n ≠ 0) : (0 : F) < Field.ofNat n := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ k =>
    induction k with
    | zero => exact zero_lt_one
    | succ m ih =>
      rw [ofNat_add_one]
      exact add_pos (ih (Nat.succ_ne_zero m)) zero_lt_one

theorem ofNat_ne_zero {n : Nat} (hn : n ≠ 0) : (Field.ofNat n : F) ≠ 0 :=
  ne_of_gt (ofNat_pos hn)

theorem mul_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  ⟨mul_nonneg ha.1 hb.1, (mul_ne_zero (ne_of_gt ha) (ne_of_gt hb)).symm⟩

theorem mul_le_mul_of_nonneg_left {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply sub_nonneg.mp
  rw [← mul_sub]
  exact mul_nonneg hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : F} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply sub_pos.mp
  rw [← mul_sub]
  exact mul_pos hc (sub_pos.mpr h)

theorem mul_lt_mul_of_pos_right {a b c : F} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : F} (ha : 0 < a) : 0 < Field.inv a := by
  apply lt_of_not_ge
  intro hle
  have h1 : 0 ≤ -Field.inv a := neg_nonneg_of_nonpos hle
  have h2 : 0 ≤ a * (-Field.inv a) := mul_nonneg ha.1 h1
  rw [mul_neg, mul_inv_cancel (ne_of_gt ha)] at h2
  have h3 : (1 : F) ≤ 0 := by
    have := neg_le_neg h2
    rw [neg_neg, neg_zero] at this
    exact this
  exact not_le_of_gt zero_lt_one h3

theorem inv_nonneg {a : F} (ha : 0 ≤ a) : 0 ≤ Field.inv a := by
  by_cases h0 : a = 0
  · subst h0; rw [inv_zero]; exact le_refl 0
  · exact le_of_lt (inv_pos ⟨ha, Ne.symm h0⟩)

theorem div_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b :=
  mul_nonneg ha (inv_nonneg hb)

theorem div_le_div_of_nonneg_right {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right h (inv_nonneg hc)

theorem div_le_iff {a b c : F} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h hb.1
    rw [div_mul_cancel a (ne_of_gt hb)] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hb))
    rw [mul_assoc, mul_inv_cancel (ne_of_gt hb), mul_one, ← div_eq_mul_inv] at h1
    exact h1

theorem le_div_iff {a b c : F} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h hc.1
    rw [div_mul_cancel b (ne_of_gt hc)] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel (ne_of_gt hc), mul_one, ← div_eq_mul_inv] at h1
    exact h1

theorem le_of_mul_le_mul_left {a b c : F} (h : c * a ≤ c * b) (hc : 0 < c) : a ≤ b := by
  have h1 := mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos hc))
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (ne_of_gt hc), one_mul, one_mul] at h1
  exact h1

/-- Classical absolute value on any ordered field. -/
noncomputable def abs (x : F) : F :=
  letI := Classical.propDecidable (0 ≤ x)
  if 0 ≤ x then x else -x

theorem abs_of_nonneg {x : F} (h : 0 ≤ x) : abs x = x := by
  unfold abs; simp [h]

theorem abs_of_nonpos {x : F} (h : x ≤ 0) : abs x = -x := by
  unfold abs
  by_cases h0 : 0 ≤ x
  · have hx : x = 0 := le_antisymm h h0
    subst hx; simp [neg_zero]
  · simp [h0]

theorem abs_nonneg (x : F) : 0 ≤ abs x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact h
  · rw [abs_of_nonpos h]; exact neg_nonneg_of_nonpos h

theorem abs_zero : abs (0 : F) = 0 := abs_of_nonneg (le_refl 0)

theorem abs_neg (x : F) : abs (-x) = abs x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonpos (neg_nonpos_of_nonneg h), neg_neg]
  · rw [abs_of_nonpos h, abs_of_nonneg (neg_nonneg_of_nonpos h)]

theorem le_abs_self (x : F) : x ≤ abs x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact le_refl x
  · rw [abs_of_nonpos h]
    exact le_trans h (neg_nonneg_of_nonpos h)

theorem neg_le_abs_self (x : F) : -x ≤ abs x := by
  have h := le_abs_self (-x)
  rw [abs_neg] at h
  exact h

theorem abs_le_iff {x b : F} : abs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    constructor
    · have h1 := neg_le_neg (le_trans (neg_le_abs_self x) h)
      rw [neg_neg] at h1
      exact h1
    · exact le_trans (le_abs_self x) h
  · rintro ⟨h1, h2⟩
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact h2
    · rw [abs_of_nonpos hx]
      have h3 := neg_le_neg h1
      rw [neg_neg] at h3
      exact h3

theorem abs_add_le (x y : F) : abs (x + y) ≤ abs x + abs y := by
  apply abs_le_iff.mpr
  constructor
  · rw [neg_add]
    have hx : -abs x ≤ x := by
      have := neg_le_neg (neg_le_abs_self x); rw [neg_neg] at this; exact this
    have hy : -abs y ≤ y := by
      have := neg_le_neg (neg_le_abs_self y); rw [neg_neg] at this; exact this
    exact add_le_add hx hy
  · exact add_le_add (le_abs_self x) (le_abs_self y)

theorem abs_mul (x y : F) : abs (x * y) = abs x * abs y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
  · have hxy : x * y ≤ 0 := by
      have h := mul_nonneg hx (neg_nonneg_of_nonpos hy)
      rw [mul_neg] at h
      have h2 := neg_le_neg h; rw [neg_neg, neg_zero] at h2; exact h2
    rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos hxy, mul_neg]
  · have hxy : x * y ≤ 0 := by
      have h := mul_nonneg (neg_nonneg_of_nonpos hx) hy
      rw [neg_mul] at h
      have h2 := neg_le_neg h; rw [neg_neg, neg_zero] at h2; exact h2
    rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos hxy, neg_mul]
  · have hxy : 0 ≤ x * y := by
      have h := mul_nonneg (neg_nonneg_of_nonpos hx) (neg_nonneg_of_nonpos hy)
      rw [neg_mul_neg] at h; exact h
    rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg hxy, neg_mul_neg]

end OrderedFieldLemmas

/-! ## Explicit Concrete Model: Exact Rationals `Q` (Non-Vacuity Proof) -/

/-- Unreduced rational representation with strictly positive denominator. -/
structure RawQ where
  num : Int
  den : Int
  den_pos : 0 < den

namespace RawQ

def equiv (a b : RawQ) : Prop := a.num * b.den = b.num * a.den

theorem equiv_refl (a : RawQ) : equiv a a := rfl

theorem equiv_symm {a b : RawQ} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : RawQ} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := by
  unfold equiv at *
  have hbpos : 0 < b.den := b.den_pos
  have hb : b.den ≠ 0 := by omega
  have h : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb h

instance instSetoid : Setoid RawQ where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def zero : RawQ := ⟨0, 1, by omega⟩
def one : RawQ := ⟨1, 1, by omega⟩

def add (a b : RawQ) : RawQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def neg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def inv (a : RawQ) : RawQ :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h' : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else zero

def le (a b : RawQ) : Prop := a.num * b.den ≤ b.num * a.den

end RawQ

/-- Exact rational numbers as the quotient of `RawQ` by cross-multiplication equivalence. -/
def Q : Type := Quotient RawQ.instSetoid

namespace Q

def mk (n d : Int) (hd : 0 < d) : Q := Quotient.mk RawQ.instSetoid ⟨n, d, hd⟩

private theorem int_mul_le_cancel_pos {x y d : Int} (hd : 0 < d) (h : x * d ≤ y * d) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hgt : y < x := by omega
    have hdiff : 0 < x - y := by omega
    have hprod : 0 < (x - y) * d := Int.mul_pos hdiff hd
    have hexp : (x - y) * d = x * d - y * d := Int.sub_mul x y d
    omega

def decEqAux : Q → Q → Bool :=
  Quotient.lift₂ (fun a b => decide (a.num * b.den = b.num * a.den)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    have hiff : a₁.num * b₁.den = b₁.num * a₁.den ↔ a₂.num * b₂.den = b₂.num * a₂.den := by
      constructor
      · intro h; exact RawQ.equiv_trans (RawQ.equiv_symm ha) (RawQ.equiv_trans h hb)
      · intro h; exact RawQ.equiv_trans ha (RawQ.equiv_trans h (RawQ.equiv_symm hb))
    simp [hiff])

instance : DecidableEq Q := fun x y =>
  if h : decEqAux x y = true then
    isTrue (by
      refine Quotient.inductionOn₂ x y (fun a b hab => ?_) h
      apply Quotient.sound
      change decide (a.num * b.den = b.num * a.den) = true at hab
      change a.num * b.den = b.num * a.den
      exact of_decide_eq_true hab)
  else
    isFalse (by
      refine Quotient.inductionOn₂ x y (fun a b hab heq => ?_) h
      have hrel : a.num * b.den = b.num * a.den := Quotient.exact heq
      apply hab
      change decide (a.num * b.den = b.num * a.den) = true
      exact @decide_eq_true (a.num * b.den = b.num * a.den) inferInstance hrel)

def qZero : Q := Quotient.mk RawQ.instSetoid RawQ.zero
def qOne : Q := Quotient.mk RawQ.instSetoid RawQ.one

def qAdd : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk RawQ.instSetoid (RawQ.add a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den) =
           (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den)
    have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
    have hb' : b₁.num * b₂.den = b₂.num * b₁.den := hb
    grind)

def qNeg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk RawQ.instSetoid (RawQ.neg a)) (by
    intro a₁ a₂ ha
    apply Quotient.sound
    change (-a₁.num) * a₂.den = (-a₂.num) * a₁.den
    have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
    grind)

def qMul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk RawQ.instSetoid (RawQ.mul a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change (a₁.num * b₁.num) * (a₂.den * b₂.den) = (a₂.num * b₂.num) * (a₁.den * b₁.den)
    have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
    have hb' : b₁.num * b₂.den = b₂.num * b₁.den := hb
    grind)

def qInv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk RawQ.instSetoid (RawQ.inv a)) (by
    intro a₁ a₂ ha
    apply Quotient.sound
    have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
    have hd1 : 0 < a₁.den := a₁.den_pos
    have hd2 : 0 < a₂.den := a₂.den_pos
    change RawQ.equiv (RawQ.inv a₁) (RawQ.inv a₂)
    unfold RawQ.inv RawQ.equiv
    split
    · next h1 =>
      have h2 : 0 < a₂.num := by
        have hp : 0 < a₁.num * a₂.den := Int.mul_pos h1 hd2
        rw [ha'] at hp
        by_cases hpos : 0 < a₂.num
        · exact hpos
        · have hle' : a₂.num ≤ 0 := by omega
          have hnp : a₂.num * a₁.den ≤ 0 := by
            have := Int.mul_nonneg (show 0 ≤ -a₂.num by omega) (show 0 ≤ a₁.den by omega)
            rw [Int.neg_mul] at this; omega
          omega
      simp only [h2, ↓reduceDIte]
      grind
    · next h1 =>
      split
      · next h1' =>
        have h2 : ¬(0 < a₂.num) := by
          intro h2p
          have hp : 0 < a₂.num * a₁.den := Int.mul_pos h2p hd1
          rw [← ha'] at hp
          have hnp : a₁.num * a₂.den ≤ 0 := by
            have := Int.mul_nonneg (show 0 ≤ -a₁.num by omega) (show 0 ≤ a₂.den by omega)
            rw [Int.neg_mul] at this; omega
          omega
        have h2' : a₂.num < 0 := by
          have hp : 0 < (-a₁.num) * a₂.den := Int.mul_pos (by omega) hd2
          rw [Int.neg_mul, ha'] at hp
          by_cases hneg : a₂.num < 0
          · exact hneg
          · have hge' : 0 ≤ a₂.num := by omega
            have hnn : 0 ≤ a₂.num * a₁.den := Int.mul_nonneg hge' (by omega)
            omega
        simp only [h2, ↓reduceDIte, h2']
        grind
      · next h1' =>
        have hz1 : a₁.num = 0 := by omega
        have hz2 : a₂.num = 0 := by
          rw [hz1, Int.zero_mul] at ha'
          have : a₂.num * a₁.den = 0 * a₁.den := by rw [Int.zero_mul]; exact ha'.symm
          exact Int.eq_of_mul_eq_mul_right (by omega) this
        simp only [hz2]
        rfl)

def qLe : Q → Q → Prop :=
  Quotient.lift₂ RawQ.le (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply propext
    unfold RawQ.le
    have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
    have hb' : b₁.num * b₂.den = b₂.num * b₁.den := hb
    have hd1 : 0 < a₁.den := a₁.den_pos
    have hd2 : 0 < a₂.den := a₂.den_pos
    have he1 : 0 < b₁.den := b₁.den_pos
    have he2 : 0 < b₂.den := b₂.den_pos
    constructor
    · intro h
      have hmul : (a₁.num * b₁.den) * (a₂.den * b₂.den) ≤ (b₁.num * a₁.den) * (a₂.den * b₂.den) :=
        Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hd2 he2))
      have lhs : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by grind
      have rhs : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by grind
      rw [lhs, rhs] at hmul
      exact int_mul_le_cancel_pos (Int.mul_pos hd1 he1) hmul
    · intro h
      have hmul : (a₂.num * b₂.den) * (a₁.den * b₁.den) ≤ (b₂.num * a₂.den) * (a₁.den * b₁.den) :=
        Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hd1 he1))
      have lhs : (a₂.num * b₂.den) * (a₁.den * b₁.den) = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by grind
      have rhs : (b₂.num * a₂.den) * (a₁.den * b₁.den) = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by grind
      rw [lhs, rhs] at hmul
      exact int_mul_le_cancel_pos (Int.mul_pos hd2 he2) hmul)

def decLeAux : Q → Q → Bool :=
  Quotient.lift₂ (fun a b => decide (a.num * b.den ≤ b.num * a.den)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    have hiff : RawQ.le a₁ b₁ ↔ RawQ.le a₂ b₂ := by
      have h1 : qLe (Quotient.mk RawQ.instSetoid a₁) (Quotient.mk RawQ.instSetoid b₁) =
                qLe (Quotient.mk RawQ.instSetoid a₂) (Quotient.mk RawQ.instSetoid b₂) := by
        rw [Quotient.sound ha, Quotient.sound hb]
      exact Eq.to_iff h1
    simp [RawQ.le] at hiff
    simp [hiff])

instance instField : Field Q where
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    change ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) * (x.den * (y.den * z.den)) =
           (x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den) * ((x.den * y.den) * z.den)
    grind
  zero_add a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change (0 * x.den + x.num * 1) * x.den = x.num * (1 * x.den); grind
  add_left_neg a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ((-x.num) * x.den + x.num * x.den) * 1 = 0 * (x.den * x.den); grind
  add_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    change (x.num * y.den + y.num * x.den) * (y.den * x.den) =
           (y.num * x.den + x.num * y.den) * (x.den * y.den)
    grind
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    change ((x.num * y.num) * z.num) * (x.den * (y.den * z.den)) =
           (x.num * (y.num * z.num)) * ((x.den * y.den) * z.den)
    grind
  one_mul a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change (1 * x.num) * x.den = x.num * (1 * x.den); grind
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    change (x.num * y.num) * (y.den * x.den) = (y.num * x.num) * (x.den * y.den)
    grind
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    change (x.num * (y.num * z.den + z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) =
           ((x.num * y.num) * (x.den * z.den) + (x.num * z.num) * (x.den * y.den)) * (x.den * (y.den * z.den))
    grind
  zero_ne_one := by
    intro h
    have hrel : (0 : Int) * 1 = 1 * 1 := Quotient.exact h
    omega
  inv_zero := by
    apply Quotient.sound
    rfl
  mul_inv_cancel a ha := by
    refine Quotient.inductionOn a (fun x hx => ?_) ha
    have hnz : x.num ≠ 0 := by
      intro h0
      apply hx
      apply Quotient.sound
      change x.num * 1 = 0 * x.den
      rw [h0]; omega
    apply Quotient.sound
    change RawQ.equiv (RawQ.mul x (RawQ.inv x)) RawQ.one
    unfold RawQ.equiv RawQ.mul RawQ.inv RawQ.one
    split
    · next hp => grind
    · next hp =>
      have hn : x.num < 0 := by omega
      simp only [hn, ↓reduceDIte]
      grind

instance instOrderedField : OrderedField Q where
  le := qLe
  le_refl a := Quotient.inductionOn a fun x => Int.le_refl _
  le_trans {a b c} h1 h2 := Quotient.inductionOn₃ a b c (fun x y z hxy hyz => by
    change x.num * z.den ≤ z.num * x.den
    change x.num * y.den ≤ y.num * x.den at hxy
    change y.num * z.den ≤ z.num * y.den at hyz
    have h1' : (x.num * y.den) * z.den ≤ (y.num * x.den) * z.den :=
      Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt z.den_pos)
    have h2' : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den :=
      Int.mul_le_mul_of_nonneg_right hyz (Int.le_of_lt x.den_pos)
    have hcomb : (x.num * z.den) * y.den ≤ (z.num * x.den) * y.den := by grind
    exact int_mul_le_cancel_pos y.den_pos hcomb) h1 h2
  le_antisymm {a b} h1 h2 := Quotient.inductionOn₂ a b (fun x y hxy hyx => by
    apply Quotient.sound
    change x.num * y.den = y.num * x.den
    change x.num * y.den ≤ y.num * x.den at hxy
    change y.num * x.den ≤ x.num * y.den at hyx
    omega) h1 h2
  le_total a b := Quotient.inductionOn₂ a b fun x y => by
    change x.num * y.den ≤ y.num * x.den ∨ y.num * x.den ≤ x.num * y.den
    omega
  add_le_add_left {a b} c h := Quotient.inductionOn₃ a b c (fun x y z hxy => by
    change (z.num * x.den + x.num * z.den) * (z.den * y.den) ≤
           (z.num * y.den + y.num * z.den) * (z.den * x.den)
    change x.num * y.den ≤ y.num * x.den at hxy
    have hzz : 0 ≤ z.den * z.den := Int.le_of_lt (Int.mul_pos z.den_pos z.den_pos)
    have hm := Int.mul_le_mul_of_nonneg_right hxy hzz
    grind) h
  mul_nonneg {a b} ha hb := Quotient.inductionOn₂ a b (fun x y hx hy => by
    change 0 * (x.den * y.den) ≤ (x.num * y.num) * 1
    change 0 * x.den ≤ x.num * 1 at hx
    change 0 * y.den ≤ y.num * 1 at hy
    have hx' : 0 ≤ x.num := by omega
    have hy' : 0 ≤ y.num := by omega
    have hprod := Int.mul_nonneg hx' hy'
    omega) ha hb

instance instDecidableLe : DecidableRel (· ≤ · : Q → Q → Prop) := fun x y =>
  if h : decLeAux x y = true then
    isTrue (by
      refine Quotient.inductionOn₂ x y (fun a b hab => ?_) h
      change decide (a.num * b.den ≤ b.num * a.den) = true at hab
      change a.num * b.den ≤ b.num * a.den
      exact of_decide_eq_true hab)
  else
    isFalse (by
      refine Quotient.inductionOn₂ x y (fun a b hab hle => ?_) h
      apply hab
      change decide (a.num * b.den ≤ b.num * a.den) = true
      exact @decide_eq_true (a.num * b.den ≤ b.num * a.den) inferInstance hle)

/-- Non-vacuity witness: `OrderedField` is explicitly inhabited by the exact rationals `Q`. -/
theorem orderedField_nonvacuous : Nonempty (OrderedField Q) := ⟨instOrderedField⟩

end Q

/-! ## Finite Sums over `Fin n` -/

section FinSum

variable {F : Type u} [Field F]

/-- Finite sum of `f : Fin n → F`. -/
def finSum : ∀ {n : Nat}, (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSum_zero_n (f : Fin 0 → F) : finSum f = 0 := rfl

theorem finSum_succ {n : Nat} (f : Fin (n + 1) → F) :
    finSum f = finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := rfl

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [finSum_succ, ih, add_zero]

theorem finSum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_add {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => symm; exact add_zero 0
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    rw [add_assoc, ← add_assoc (finSum fun i : Fin k => g i.castSucc),
        add_comm (finSum fun i : Fin k => g i.castSucc) (f (Fin.last k)),
        add_assoc (f (Fin.last k)), ← add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → F) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => symm; exact neg_zero
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih, neg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  have h1 : finSum (fun i => f i - g i) = finSum (fun i => f i + (-g i)) := rfl
  rw [h1, finSum_add, finSum_neg, ← sub_eq_add_neg]

theorem finSum_mul_left {n : Nat} (c : F) (f : Fin n → F) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => symm; exact mul_zero c
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih, left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → F) (c : F) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => symm; exact zero_mul c
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih, right_distrib]

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → F) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [finSum_zero_n]
    symm
    exact finSum_zero
  | succ k ih =>
    rw [finSum_succ, ih]
    rw [← finSum_add]
    apply finSum_congr
    intro j
    rfl

theorem finSum_single {n : Nat} (k : Fin n) (c : F) :
    finSum (fun i : Fin n => if i = k then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    rw [finSum_succ]
    refine Fin.lastCases ?_ ?_ k
    · have hzero : finSum (fun i : Fin m => if i.castSucc = Fin.last m then c else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero
        · intro i
          have hne : i.castSucc ≠ Fin.last m := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hne]
      rw [hzero, zero_add]
      simp
    · intro j
      have hlast : Fin.last m ≠ j.castSucc := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hcast : ∀ i : Fin m, (if i.castSucc = j.castSucc then c else 0) = (if i = j then c else 0) := by
        intro i
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
          simp [hij, hne]
      rw [finSum_congr hcast, ih j]
      simp [hlast, add_zero]

/-- Reindexing a finite sum along any bijection `σ` with inverse `τ`. -/
theorem finSum_reindex {n : Nat} (σ τ : Fin n → Fin n)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) (f : Fin n → F) :
    finSum (fun i => f (σ i)) = finSum f := by
  have h1 : finSum (fun i => f (σ i)) =
            finSum (fun i => finSum (fun k => if k = σ i then f k else 0)) := by
    apply finSum_congr
    intro i
    symm
    have h := finSum_single (σ i) (f (σ i))
    rw [← h]
    apply finSum_congr
    intro k
    by_cases hk : k = σ i
    · subst hk; simp
    · simp [hk]
  rw [h1, finSum_swap]
  apply finSum_congr
  intro k
  have h2 : ∀ i : Fin n, (if k = σ i then f k else 0) = (if i = τ k then f k else 0) := by
    intro i
    have hiff : k = σ i ↔ i = τ k := by
      constructor
      · intro h; rw [h, hτσ]
      · intro h; rw [h, hστ]
    by_cases h : k = σ i
    · have h' : i = τ k := hiff.mp h
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
    · have h' : i ≠ τ k := fun heq => h (hiff.mpr heq)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]
  rw [finSum_congr h2, finSum_single]

end FinSum

section OrderedFinSum

variable {F : Type u} [OrderedField F]

theorem finSum_nonneg {n : Nat} {f : Fin n → F} (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    rw [finSum_succ]
    exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_le_finSum {n : Nat} {f g : Fin n → F} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  apply sub_nonneg.mp
  rw [← finSum_sub]
  exact finSum_nonneg (fun i => sub_nonneg.mpr (h i))

theorem finSum_eq_zero_iff_of_nonneg {n : Nat} {f : Fin n → F} (h : ∀ i, 0 ≤ f i) :
    finSum f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro hsum
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ k ih =>
      rw [finSum_succ] at hsum
      have hs : 0 ≤ finSum (fun i : Fin k => f i.castSucc) := finSum_nonneg (fun i => h i.castSucc)
      have hl : 0 ≤ f (Fin.last k) := h (Fin.last k)
      have hlast0 : f (Fin.last k) = 0 := by
        apply le_antisymm _ hl
        have hle : f (Fin.last k) ≤ finSum (fun i : Fin k => f i.castSucc) + f (Fin.last k) := by
          have := add_le_add_right (f (Fin.last k)) hs
          rw [zero_add] at this
          exact this
        rw [hsum] at hle
        exact hle
      have hrest0 : finSum (fun i : Fin k => f i.castSucc) = 0 := by
        rw [hlast0, add_zero] at hsum
        exact hsum
      have ih' := ih (fun i => h i.castSucc) hrest0
      intro i
      exact Fin.lastCases hlast0 ih' i
  · intro hall
    rw [finSum_congr hall]
    exact finSum_zero

theorem abs_finSum_le {n : Nat} (f : Fin n → F) :
    abs (finSum f) ≤ finSum (fun i => abs (f i)) := by
  induction n with
  | zero => rw [finSum_zero_n, finSum_zero_n, abs_zero]; exact le_refl 0
  | succ k ih =>
    rw [finSum_succ, finSum_succ]
    exact le_trans (abs_add_le _ _) (add_le_add_right _ (ih (fun i => f i.castSucc)))

theorem finSum_sq_nonneg {n : Nat} (f : Fin n → F) :
    0 ≤ finSum (fun i => f i * f i) :=
  finSum_nonneg (fun i => sq_nonneg (f i))

/-- Algebraic Lagrange / Cauchy-Schwarz identity for finite sums over any ordered field:
    `(∑ a_i b_i)^2 ≤ (∑ a_i^2) (∑ b_i^2)`. -/
theorem cauchy_schwarz {n : Nat} (a b : Fin n → F) :
    finSum (fun i => a i * b i) * finSum (fun i => a i * b i) ≤
      finSum (fun i => a i * a i) * finSum (fun i => b i * b i) := by
  let A := finSum (fun i => a i * a i)
  let B := finSum (fun i => b i * b i)
  let C := finSum (fun i => a i * b i)
  have hnn : 0 ≤ finSum (fun i => finSum (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    finSum_nonneg (fun i => finSum_nonneg (fun j => sq_nonneg _))
  have hexpand : ∀ i j : Fin n,
      (a i * b j - a j * b i) * (a i * b j - a j * b i) =
      (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) -
      (2 : F) * ((a i * b i) * (a j * b j)) := by
    intro i j
    rw [sub_mul, mul_sub, mul_sub]
    have t1 : (a i * b j) * (a i * b j) = (a i * a i) * (b j * b j) := by
      rw [mul_assoc, ← mul_assoc (b j) (a i) (b j), mul_comm (b j) (a i),
          mul_assoc (a i) (b j) (b j), ← mul_assoc]
    have t2 : (a j * b i) * (a j * b i) = (a j * a j) * (b i * b i) := by
      rw [mul_assoc, ← mul_assoc (b i) (a j) (b i), mul_comm (b i) (a j),
          mul_assoc (a j) (b i) (b i), ← mul_assoc]
    have t3 : (a i * b j) * (a j * b i) = (a i * b i) * (a j * b j) := by
      calc (a i * b j) * (a j * b i)
          = a i * (b j * (a j * b i)) := mul_assoc _ _ _
        _ = a i * ((b j * a j) * b i) := by rw [← mul_assoc (b j) (a j) (b i)]
        _ = a i * ((a j * b j) * b i) := by rw [mul_comm (b j) (a j)]
        _ = a i * (b i * (a j * b j)) := by rw [mul_comm (a j * b j) (b i)]
        _ = (a i * b i) * (a j * b j) := (mul_assoc _ _ _).symm
    have t4 : (a j * b i) * (a i * b j) = (a i * b i) * (a j * b j) := by
      rw [mul_comm, t3]
    rw [t1, t2, t3, t4]
    have h2 : (2 : F) * ((a i * b i) * (a j * b j)) =
        (a i * b i) * (a j * b j) + (a i * b i) * (a j * b j) := by
      rw [two_eq_one_add_one, right_distrib, one_mul]
    rw [h2]
    have hcomb : ∀ X Y Z : F, X - Z - (Z - Y) = X + Y - (Z + Z) := by
      intro X Y Z
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_add]
      rw [add_assoc, add_assoc]
      congr 1
      rw [add_comm (-Z) (-Z + Y), add_assoc, add_comm Y (-Z), ← add_assoc, add_comm (-Z + -Z) Y]
    exact hcomb _ _ _
  have hsum : finSum (fun i => finSum (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      (2 : F) * (A * B - C * C) := by
    have hrewrite : finSum (fun i => finSum (fun j =>
        (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
        finSum (fun i => finSum (fun j =>
          (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) -
          (2 : F) * ((a i * b i) * (a j * b j)))) :=
      finSum_congr (fun i => finSum_congr (fun j => hexpand i j))
    rw [hrewrite]
    simp only [finSum_sub, finSum_add, finSum_mul_left, finSum_mul_right]
    change (A * B + A * B) - (2 : F) * (C * C) = (2 : F) * (A * B - C * C)
    rw [mul_sub]
    have h2ab : (2 : F) * (A * B) = A * B + A * B := by
      rw [two_eq_one_add_one, right_distrib, one_mul]
    rw [h2ab]
  rw [hsum] at hnn
  have hdiff : 0 ≤ A * B - C * C := by
    apply le_of_mul_le_mul_left (c := (2 : F)) _ zero_lt_two
    rw [mul_zero]
    exact hnn
  exact sub_nonneg.mp hdiff

end OrderedFinSum

end QuantumGR
