import QuantumGR.FieldAlgebra

/-!
# QuantumGR.WeinbergWitten

Formal verification of the **Weinberg-Witten (1980) Helicity Selection Algebraic Obstruction**:
* Complexification `ComplexPair F` over any `OrderedField F` with `normSq`, `conj`, `zpow`,
  and `eigenspace_orthogonality`.
* Exact infinite-order rational `SO(2, F)` rotation `rot345 = 3/5 + (4/5) i` proved via the
  modular Gaussian-integer invariant `(3 + 4i)^k ≡ 3 + 4i (mod 5)` for all `k ≥ 1`.
* `weinberg_witten_helicity_obstruction`: any rank-≤2 covariant tensor component (`|m| ≤ 2`)
  between helicity-`λ` states with `|λ| ≥ 2` transforming covariantly under `rot345` MUST vanish.
* `weinberg_witten_general_so2`: general faithful `SO(2)` little-group character formulation.
-/

namespace QuantumGR

section WeinbergWitten

private theorem ww_ofNat_add_eq {F : Type u} [OrderedField F] (a b : Nat) :
    (Field.ofNat a : F) + Field.ofNat b = Field.ofNat (a + b) := by
  induction b with
  | zero => change Field.ofNat a + 0 = Field.ofNat a; exact add_zero _
  | succ j ihj =>
    rw [ofNat_add_one, ← add_assoc, ihj, ← ofNat_add_one]
    rfl

private theorem ww_ofNat_mul_eq {F : Type u} [OrderedField F] (m n : Nat) :
    (Field.ofNat m : F) * Field.ofNat n = Field.ofNat (m * n) := by
  induction m with
  | zero => rw [Nat.zero_mul]; exact zero_mul _
  | succ k ih =>
    rw [ofNat_add_one, right_distrib, one_mul, ih, ww_ofNat_add_eq, Nat.succ_mul]

/-- Complexification `F[i]` of an `OrderedField F` (pairs `(re, im)`). -/
structure ComplexPair (F : Type u) where
  re : F
  im : F

namespace ComplexPair

variable {F : Type u} [OrderedField F]

def zero : ComplexPair F := ⟨0, 0⟩
def one : ComplexPair F := ⟨1, 0⟩

def add (z w : ComplexPair F) : ComplexPair F :=
  ⟨z.re + w.re, z.im + w.im⟩

def neg (z : ComplexPair F) : ComplexPair F :=
  ⟨-z.re, -z.im⟩

def sub (z w : ComplexPair F) : ComplexPair F :=
  ⟨z.re - w.re, z.im - w.im⟩

def mul (z w : ComplexPair F) : ComplexPair F :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def normSq (z : ComplexPair F) : F := z.re * z.re + z.im * z.im

omit [OrderedField F] in
theorem ext_iff {z w : ComplexPair F} : z = w ↔ z.re = w.re ∧ z.im = w.im := by
  cases z; cases w; simp

theorem sub_self (z : ComplexPair F) : sub z z = zero := by
  rw [ext_iff]; exact ⟨QuantumGR.sub_self z.re, QuantumGR.sub_self z.im⟩

theorem sub_eq_zero_iff {z w : ComplexPair F} : sub z w = zero ↔ z = w := by
  rw [ext_iff, ext_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨QuantumGR.sub_eq_zero_iff.mp h1, QuantumGR.sub_eq_zero_iff.mp h2⟩,
         fun ⟨h1, h2⟩ => ⟨QuantumGR.sub_eq_zero_iff.mpr h1, QuantumGR.sub_eq_zero_iff.mpr h2⟩⟩

theorem sub_mul (z w v : ComplexPair F) :
    mul (sub z w) v = sub (mul z v) (mul w v) := by
  rw [ext_iff]
  dsimp only [mul, sub]
  constructor
  · rw [QuantumGR.sub_mul, QuantumGR.sub_mul]
    have h : ∀ a b c d : F, (a - b) - (c - d) = (a - c) - (b - d) := by
      intro a b c d
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg]
      rw [add_assoc, add_assoc]
      congr 1
      rw [← add_assoc (-b) (-c) d, add_comm (-b) (-c), add_assoc (-c) (-b) d]
    exact h _ _ _ _
  · rw [QuantumGR.sub_mul, QuantumGR.sub_mul]
    have h : ∀ a b c d : F, (a - b) + (c - d) = (a + c) - (b + d) := by
      intro a b c d
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
      rw [add_assoc, ← add_assoc (-b) c (-d), add_comm (-b) c, add_assoc c (-b) (-d), ← add_assoc]
    exact h _ _ _ _

theorem normSq_mul (z w : ComplexPair F) :
    normSq (mul z w) = normSq z * normSq w := by
  unfold normSq mul
  rw [QuantumGR.sub_mul, QuantumGR.mul_sub, QuantumGR.mul_sub,
      right_distrib, left_distrib, left_distrib]
  have t1 : (z.re * w.re) * (z.re * w.re) = (z.re * z.re) * (w.re * w.re) := by
    rw [mul_assoc, ← mul_assoc w.re z.re w.re, mul_comm w.re z.re,
        mul_assoc z.re w.re w.re, ← mul_assoc]
  have t2 : (z.im * w.im) * (z.im * w.im) = (z.im * z.im) * (w.im * w.im) := by
    rw [mul_assoc, ← mul_assoc w.im z.im w.im, mul_comm w.im z.im,
        mul_assoc z.im w.im w.im, ← mul_assoc]
  have t3 : (z.re * w.im) * (z.re * w.im) = (z.re * z.re) * (w.im * w.im) := by
    rw [mul_assoc, ← mul_assoc w.im z.re w.im, mul_comm w.im z.re,
        mul_assoc z.re w.im w.im, ← mul_assoc]
  have t4 : (z.im * w.re) * (z.im * w.re) = (z.im * z.im) * (w.re * w.re) := by
    rw [mul_assoc, ← mul_assoc w.re z.im w.re, mul_comm w.re z.im,
        mul_assoc z.im w.re w.re, ← mul_assoc]
  have c1 : (z.re * w.re) * (z.im * w.im) = (z.re * w.im) * (z.im * w.re) := by
    calc (z.re * w.re) * (z.im * w.im)
        = z.re * (w.re * (z.im * w.im)) := mul_assoc _ _ _
      _ = z.re * ((w.re * z.im) * w.im) := by rw [← mul_assoc w.re z.im w.im]
      _ = z.re * (w.im * (w.re * z.im)) := by rw [mul_comm (w.re * z.im) w.im]
      _ = z.re * (w.im * (z.im * w.re)) := by rw [mul_comm w.re z.im]
      _ = (z.re * w.im) * (z.im * w.re) := (mul_assoc _ _ _).symm
  have c2 : (z.im * w.im) * (z.re * w.re) = (z.re * w.im) * (z.im * w.re) := by
    rw [mul_comm, c1]
  have c3 : (z.im * w.re) * (z.re * w.im) = (z.re * w.im) * (z.im * w.re) := mul_comm _ _
  rw [t1, t2, t3, t4, c1, c2, c3]
  have hrhs : (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im) =
      ((z.re * z.re) * (w.re * w.re) + (z.re * z.re) * (w.im * w.im)) +
      ((z.im * z.im) * (w.re * w.re) + (z.im * z.im) * (w.im * w.im)) := by
    rw [right_distrib, left_distrib, left_distrib]
  rw [hrhs]
  let A := (z.re * z.re) * (w.re * w.re)
  let B := (z.im * z.im) * (w.im * w.im)
  let C := (z.re * z.re) * (w.im * w.im)
  let D := (z.im * z.im) * (w.re * w.re)
  let X := (z.re * w.im) * (z.im * w.re)
  change (A - X - (X - B)) + (C + X + (X + D)) = (A + C) + (D + B)
  have h1 : A - X - (X - B) = (A + B) + (-(X + X)) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_add]
    rw [add_assoc, add_assoc]
    congr 1
    rw [add_comm (-X) (-X + B), add_assoc, add_comm B (-X), ← add_assoc, add_comm (-X + -X) B]
  have h2 : C + X + (X + D) = (C + D) + (X + X) := by
    rw [add_assoc C X (X + D), ← add_assoc X X D, add_comm (X + X) D, ← add_assoc C D (X + X)]
  rw [h1, h2]
  rw [add_assoc (A + B) (-(X + X)), ← add_assoc (-(X + X)) (C + D),
      add_comm (-(X + X)) (C + D), add_assoc (C + D) (-(X + X)),
      add_left_neg, add_zero]
  rw [add_assoc A B (C + D), ← add_assoc B C D, add_comm B C, add_assoc C B D,
      add_comm B D, ← add_assoc A C (D + B)]

theorem normSq_eq_zero_iff {z : ComplexPair F} : normSq z = 0 ↔ z = zero := by
  constructor
  · intro h
    unfold normSq at h
    have hre_nn : 0 ≤ z.re * z.re := sq_nonneg z.re
    have him_nn : 0 ≤ z.im * z.im := sq_nonneg z.im
    have hre2 : z.re * z.re = 0 := by
      apply le_antisymm _ hre_nn
      have hle := add_le_add_left (z.re * z.re) him_nn
      rw [add_zero, h] at hle
      exact hle
    have him2 : z.im * z.im = 0 := by
      rw [hre2, zero_add] at h; exact h
    have hre0 : z.re = 0 := by
      rcases mul_eq_zero.mp hre2 with h0 | h0 <;> exact h0
    have him0 : z.im = 0 := by
      rcases mul_eq_zero.mp him2 with h0 | h0 <;> exact h0
    rw [ext_iff]; exact ⟨hre0, him0⟩
  · intro h; subst h; unfold normSq zero; rw [mul_zero, add_zero]

theorem mul_eq_zero_iff {z w : ComplexPair F} :
    mul z w = zero ↔ z = zero ∨ w = zero := by
  constructor
  · intro h
    have hn : normSq (mul z w) = 0 := normSq_eq_zero_iff.mpr h
    rw [normSq_mul] at hn
    rcases mul_eq_zero.mp hn with hz | hw
    · exact Or.inl (normSq_eq_zero_iff.mp hz)
    · exact Or.inr (normSq_eq_zero_iff.mp hw)
  · rintro (rfl | rfl)
    · rw [ext_iff]; dsimp only [mul, zero]; simp [zero_mul, QuantumGR.sub_self, add_zero]
    · rw [ext_iff]; dsimp only [mul, zero]; simp [mul_zero, QuantumGR.sub_self, add_zero]

/-- Eigenspace orthogonality in `ComplexPair F`:
    if `λ₁ · M = λ₂ · M` and `λ₁ ≠ λ₂`, then `M = 0`. -/
theorem eigenspace_orthogonality {lam1 lam2 M : ComplexPair F}
    (hcov : mul lam1 M = mul lam2 M) (hne : lam1 ≠ lam2) : M = zero := by
  have hsub : mul (sub lam1 lam2) M = zero := by
    rw [sub_mul, hcov, sub_self]
  rcases mul_eq_zero_iff.mp hsub with hdiff | hM
  · exact False.elim (hne (sub_eq_zero_iff.mp hdiff))
  · exact hM

/-- Natural-number power of a `ComplexPair F`. -/
def npow (z : ComplexPair F) : Nat → ComplexPair F
  | 0 => one
  | k + 1 => mul (npow z k) z

/-- Conjugate `a - bi` of `a + bi`. -/
def conj (z : ComplexPair F) : ComplexPair F := ⟨z.re, -z.im⟩

/-- Integer power of a unit complex number (`normSq z = 1`), using `z⁻¹ = conj z`. -/
def zpow (z : ComplexPair F) : Int → ComplexPair F
  | Int.ofNat k => npow z k
  | Int.negSucc k => npow (conj z) (k + 1)

theorem mul_comm (z w : ComplexPair F) : mul z w = mul w z := by
  rw [ext_iff]; unfold mul
  constructor
  · rw [QuantumGR.mul_comm z.re w.re, QuantumGR.mul_comm z.im w.im]
  · rw [QuantumGR.mul_comm z.re w.im, QuantumGR.mul_comm z.im w.re, add_comm]

theorem mul_assoc (a b c : ComplexPair F) : mul (mul a b) c = mul a (mul b c) := by
  rw [ext_iff]; dsimp only [mul]
  constructor
  · rw [QuantumGR.sub_mul, right_distrib, QuantumGR.mul_sub, left_distrib,
        QuantumGR.mul_assoc, QuantumGR.mul_assoc, QuantumGR.mul_assoc, QuantumGR.mul_assoc]
    have h : ∀ p q r s : F, (p - q) - (r + s) = p - r - (s + q) := by
      intro p q r s
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add]
      rw [add_assoc, add_assoc]
      congr 1
      rw [← add_assoc (-q) (-r) (-s), add_comm (-q) (-r), add_assoc (-r) (-q) (-s),
          add_comm (-q) (-s)]
    exact h _ _ _ _
  · rw [QuantumGR.sub_mul, right_distrib, left_distrib, QuantumGR.mul_sub,
        QuantumGR.mul_assoc, QuantumGR.mul_assoc, QuantumGR.mul_assoc, QuantumGR.mul_assoc]
    have h : ∀ p q r s : F, (p - q) + (r + s) = (p + r) + (s - q) := by
      intro p q r s
      rw [sub_eq_add_neg, sub_eq_add_neg]
      rw [add_assoc p (-q) (r + s), ← add_assoc (-q) r s, add_comm (-q) r,
          add_assoc r (-q) s, add_comm (-q) s, ← add_assoc p r (s + -q)]
    exact h _ _ _ _

theorem one_mul (z : ComplexPair F) : mul one z = z := by
  rw [ext_iff]; dsimp only [mul, one]
  exact ⟨by rw [QuantumGR.one_mul, zero_mul, sub_zero],
         by rw [QuantumGR.one_mul, zero_mul, add_zero]⟩

theorem mul_one (z : ComplexPair F) : mul z one = z := by
  rw [mul_comm, one_mul]

theorem mul_conj (z : ComplexPair F) : mul z (conj z) = ⟨normSq z, 0⟩ := by
  rw [ext_iff]; dsimp only [mul, conj, normSq]
  exact ⟨by rw [mul_neg, sub_eq_add_neg, neg_neg],
         by rw [mul_neg, QuantumGR.mul_comm z.im z.re, add_left_neg]⟩

theorem npow_add (z : ComplexPair F) (m n : Nat) :
    npow z (m + n) = mul (npow z m) (npow z n) := by
  induction n with
  | zero => rw [Nat.add_zero]; symm; exact mul_one _
  | succ k ih =>
    rw [Nat.add_succ, npow, npow, ih, mul_assoc]

theorem npow_mul_conj_npow (z : ComplexPair F) (hz : normSq z = 1) (m : Nat) :
    mul (npow z m) (npow (conj z) m) = one := by
  induction m with
  | zero => exact one_mul one
  | succ k ih =>
    rw [npow, npow]
    calc mul (mul (npow z k) z) (mul (npow (conj z) k) (conj z))
        = mul (mul (npow z k) (npow (conj z) k)) (mul z (conj z)) := by
            rw [mul_assoc, ← mul_assoc z (npow (conj z) k) (conj z),
                mul_comm z (npow (conj z) k), mul_assoc (npow (conj z) k) z (conj z),
                ← mul_assoc]
      _ = mul one ⟨normSq z, 0⟩ := by rw [ih, mul_conj]
      _ = one := by rw [hz, one_mul]; rfl

theorem zpow_add (z : ComplexPair F) (hz : normSq z = 1) (m n : Int) :
    zpow z (m + n) = mul (zpow z m) (zpow z n) := by
  have hcancel_nat : ∀ a b : Nat,
      mul (npow z a) (npow (conj z) b) =
        if b ≤ a then npow z (a - b) else npow (conj z) (b - a) := by
    intro a b
    by_cases hba : b ≤ a
    · have hab : a = (a - b) + b := by omega
      have h1 : mul (npow z ((a - b) + b)) (npow (conj z) b) = npow z (a - b) := by
        rw [npow_add, mul_assoc, npow_mul_conj_npow z hz b, mul_one]
      rw [← hab] at h1
      rw [h1]; simp [hba]
    · have hab : b = (b - a) + a := by omega
      have h1 : mul (npow z a) (npow (conj z) ((b - a) + a)) = npow (conj z) (b - a) := by
        rw [npow_add, mul_comm (npow (conj z) (b - a)) (npow (conj z) a),
            ← mul_assoc, npow_mul_conj_npow z hz a, one_mul]
      rw [← hab] at h1
      rw [h1]; simp [hba]
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b =>
      change npow z (a + b) = mul (npow z a) (npow z b)
      exact npow_add z a b
    | negSucc b =>
      rw [zpow, zpow, hcancel_nat a (b + 1)]
      by_cases h : b + 1 ≤ a
      · have heq : (Int.ofNat a + Int.negSucc b) = Int.ofNat (a - (b + 1)) := by
          change (a : Int) + (-((b + 1 : Nat) : Int)) = ((a - (b + 1) : Nat) : Int)
          omega
        rw [heq]; simp [h]; rfl
      · have heq : (Int.ofNat a + Int.negSucc b) = Int.negSucc (b - a) := by
          change (a : Int) + (-((b + 1 : Nat) : Int)) = -(((b - a + 1 : Nat) : Int))
          omega
        have hsub : b + 1 - a = (b - a) + 1 := by omega
        rw [heq]; simp [h, hsub]; rfl
  | negSucc a =>
    cases n with
    | ofNat b =>
      rw [zpow, zpow, mul_comm, hcancel_nat b (a + 1)]
      by_cases h : a + 1 ≤ b
      · have heq : (Int.negSucc a + Int.ofNat b) = Int.ofNat (b - (a + 1)) := by
          change (-((a + 1 : Nat) : Int)) + (b : Int) = ((b - (a + 1) : Nat) : Int)
          omega
        rw [heq]; simp [h]; rfl
      · have heq : (Int.negSucc a + Int.ofNat b) = Int.negSucc (a - b) := by
          change (-((a + 1 : Nat) : Int)) + (b : Int) = -(((a - b + 1 : Nat) : Int))
          omega
        have hsub : a + 1 - b = (a - b) + 1 := by omega
        rw [heq]; simp [h, hsub]; rfl
    | negSucc b =>
      have heq : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by
        change (-((a + 1 : Nat) : Int)) + (-((b + 1 : Nat) : Int)) = -(((a + b + 2 : Nat) : Int))
        omega
      rw [heq, zpow, zpow, zpow]
      have hidx : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
      rw [hidx]
      exact npow_add (conj z) (a + 1) (b + 1)

end ComplexPair

/-! ### Exact Infinite-Order Rational Rotation `z₀ = (3/5) + (4/5) i ∈ SO(2, F)` -/

/-- Exact Gaussian integer powers `(3 + 4i)^k` via pairs of integers `(a_k, b_k)`. -/
private def gaussPow34 : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 =>
    let (a, b) := gaussPow34 k
    (3 * a - 4 * b, 4 * a + 3 * b)

/-- Key modular invariant: for EVERY `k ≥ 1`, `(3 + 4i)^k ≡ 3 + 4i (mod 5)`,
    hence its imaginary part is NEVER zero! -/
private theorem gaussPow34_mod5 (k : Nat) (hk : 0 < k) :
    (gaussPow34 k).1 % 5 = 3 ∧ (gaussPow34 k).2 % 5 = 4 := by
  cases k with
  | zero => omega
  | succ m =>
    induction m with
    | zero => decide
    | succ j ih =>
      have ⟨h1, h2⟩ := ih (by omega)
      unfold gaussPow34
      dsimp only
      omega

private theorem gaussPow34_im_ne_zero (k : Nat) (hk : 0 < k) :
    (gaussPow34 k).2 ≠ 0 := by
  have h := (gaussPow34_mod5 k hk).2
  omega

/-- Cast an integer into any `Field F`. -/
def ofInt {F : Type u} [Field F] : Int → F
  | Int.ofNat n => Field.ofNat n
  | Int.negSucc n => -Field.ofNat (n + 1)

section OfIntLemmas

variable {F : Type u} [OrderedField F]

private theorem ofInt_ofNat (n : Nat) : (ofInt (Int.ofNat n) : F) = Field.ofNat n := rfl

private theorem ofInt_zero : (ofInt 0 : F) = 0 := rfl

private theorem ofInt_one : (ofInt 1 : F) = 1 := rfl

private theorem ofInt_neg (a : Int) : (ofInt (-a) : F) = -(ofInt a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero.symm
    | succ k => rfl
  | negSucc k =>
    change (Field.ofNat (k + 1) : F) = -(-Field.ofNat (k + 1))
    exact (neg_neg _).symm

private theorem ofInt_add (a b : Int) : (ofInt (a + b) : F) = ofInt a + ofInt b := by
  have hnat_sub : ∀ m n : Nat, n ≤ m →
      (Field.ofNat (m - n) : F) = Field.ofNat m - Field.ofNat n := by
    intro m n hnm
    have heq : (Field.ofNat (m - n) : F) + Field.ofNat n = Field.ofNat m := by
      rw [ww_ofNat_add_eq, Nat.sub_add_cancel hnm]
    have h1 := congrArg (· - Field.ofNat n) heq
    rw [add_sub_cancel] at h1
    exact h1
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact (ww_ofNat_add_eq m n).symm
    | negSucc n =>
      by_cases h : n + 1 ≤ m
      · have h1 : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
          change (m : Int) + (-((n + 1 : Nat) : Int)) = ((m - (n + 1) : Nat) : Int)
          omega
        rw [h1, ofInt_ofNat, hnat_sub m (n + 1) h]
        rfl
      · have h1 : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
          change (m : Int) + (-((n + 1 : Nat) : Int)) = -(((n - m + 1 : Nat) : Int))
          omega
        have h2 : n + 1 - m = (n - m) + 1 := by omega
        rw [h1]
        change -(Field.ofNat (n - m + 1) : F) = Field.ofNat m + -(Field.ofNat (n + 1))
        rw [← h2, hnat_sub (n + 1) m (by omega), neg_sub, sub_eq_add_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      by_cases h : m + 1 ≤ n
      · have h1 : Int.negSucc m + Int.ofNat n = Int.ofNat (n - (m + 1)) := by
          change (-((m + 1 : Nat) : Int)) + (n : Int) = ((n - (m + 1) : Nat) : Int)
          omega
        rw [h1, ofInt_ofNat, hnat_sub n (m + 1) h, sub_eq_add_neg, add_comm]
        rfl
      · have h1 : Int.negSucc m + Int.ofNat n = Int.negSucc (m - n) := by
          change (-((m + 1 : Nat) : Int)) + (n : Int) = -(((m - n + 1 : Nat) : Int))
          omega
        have h2 : m + 1 - n = (m - n) + 1 := by omega
        rw [h1]
        change -(Field.ofNat (m - n + 1) : F) = -(Field.ofNat (m + 1)) + Field.ofNat n
        rw [← h2, hnat_sub (m + 1) n (by omega), neg_sub, sub_eq_add_neg, add_comm]
    | negSucc n =>
      have h1 : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        change (-((m + 1 : Nat) : Int)) + (-((n + 1 : Nat) : Int)) = -(((m + n + 2 : Nat) : Int))
        omega
      rw [h1]
      change -(Field.ofNat (m + n + 1 + 1) : F) = -(Field.ofNat (m + 1)) + -(Field.ofNat (n + 1))
      have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h2, ← ww_ofNat_add_eq, neg_add]

private theorem ofInt_sub (a b : Int) : (ofInt (a - b) : F) = ofInt a - ofInt b := by
  have h : a - b = a + (-b) := by omega
  rw [h, ofInt_add, ofInt_neg, sub_eq_add_neg]

private theorem ofInt_mul (a b : Int) : (ofInt (a * b) : F) = ofInt a * ofInt b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact (ww_ofNat_mul_eq m n).symm
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        change (m : Int) * (-((n + 1 : Nat) : Int)) = -(((m * (n + 1) : Nat) : Int))
        rw [Int.mul_neg]; rfl
      rw [h1, ofInt_neg, ofInt_ofNat, ← ww_ofNat_mul_eq]
      change -(Field.ofNat m * Field.ofNat (n + 1)) = Field.ofNat m * (-Field.ofNat (n + 1))
      exact (mul_neg _ _).symm
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        change (-((m + 1 : Nat) : Int)) * (n : Int) = -((((m + 1) * n : Nat) : Int))
        rw [Int.neg_mul]; rfl
      rw [h1, ofInt_neg, ofInt_ofNat, ← ww_ofNat_mul_eq]
      change -(Field.ofNat (m + 1) * Field.ofNat n) = (-Field.ofNat (m + 1)) * Field.ofNat n
      exact (neg_mul _ _).symm
    | negSucc n =>
      have h1 : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        change (-((m + 1 : Nat) : Int)) * (-((n + 1 : Nat) : Int)) = (((m + 1) * (n + 1) : Nat) : Int)
        rw [Int.neg_mul_neg]; rfl
      rw [h1, ofInt_ofNat, ← ww_ofNat_mul_eq]
      change Field.ofNat (m + 1) * Field.ofNat (n + 1) = (-Field.ofNat (m + 1)) * (-Field.ofNat (n + 1))
      exact (neg_mul_neg _ _).symm

private theorem ofInt_ne_zero {a : Int} (ha : a ≠ 0) : (ofInt a : F) ≠ 0 := by
  cases a with
  | ofNat n =>
    have hn : n ≠ 0 := by
      intro h0; subst h0; exact ha rfl
    exact ofNat_ne_zero hn
  | negSucc n =>
    change -(Field.ofNat (n + 1) : F) ≠ 0
    intro h
    have h1 := congrArg Neg.neg h
    rw [neg_neg, neg_zero] at h1
    exact ofNat_ne_zero (Nat.succ_ne_zero n) h1

/-- Rational `SO(2)` rotation `z₀ = 3/5 + (4/5) i` in any `OrderedField F`. -/
def rot345 : ComplexPair F := ⟨(3 : F) / 5, (4 : F) / 5⟩

theorem rot345_normSq : ComplexPair.normSq (rot345 (F := F)) = 1 := by
  unfold ComplexPair.normSq rot345
  have hmul : ∀ a b : F, (a / 5) * (b / 5) = (a * b) / (5 * 5) := by
    intro a b
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul]
    rw [mul_assoc, ← mul_assoc (Field.inv 5) b (Field.inv 5),
        mul_comm (Field.inv 5) b, mul_assoc b (Field.inv 5) (Field.inv 5), ← mul_assoc]
  rw [hmul 3 3, hmul 4 4, ← add_div]
  have h33 : (3 : F) * 3 = Field.ofNat 9 := ww_ofNat_mul_eq 3 3
  have h44 : (4 : F) * 4 = Field.ofNat 16 := ww_ofNat_mul_eq 4 4
  have h55 : (5 : F) * 5 = Field.ofNat 25 := ww_ofNat_mul_eq 5 5
  have h916 : (Field.ofNat 9 : F) + Field.ofNat 16 = Field.ofNat 25 := ww_ofNat_add_eq 9 16
  rw [h33, h44, h55, h916]
  exact div_self (ofNat_ne_zero (by omega))

private def pow5 (k : Nat) : F := Field.ofNat (5 ^ k)

private theorem pow5_ne_zero (k : Nat) : (pow5 k : F) ≠ 0 := by
  unfold pow5
  apply ofNat_ne_zero
  induction k with
  | zero => omega
  | succ j ih =>
    rw [Nat.pow_succ]
    omega

private theorem rot345_npow_eq (k : Nat) :
    ComplexPair.npow (rot345 (F := F)) k =
      ⟨ofInt (gaussPow34 k).1 / pow5 k, ofInt (gaussPow34 k).2 / pow5 k⟩ := by
  induction k with
  | zero =>
    rw [ComplexPair.ext_iff]
    dsimp only [ComplexPair.npow, ComplexPair.one, gaussPow34, pow5]
    rw [Nat.pow_zero, ofInt_one, ofInt_zero]
    exact ⟨(div_one (1 : F)).symm, (zero_div (1 : F)).symm⟩
  | succ m ih =>
    rw [ComplexPair.npow, ih]
    have hgp : gaussPow34 (m + 1) =
        (3 * (gaussPow34 m).1 - 4 * (gaussPow34 m).2,
         4 * (gaussPow34 m).1 + 3 * (gaussPow34 m).2) := rfl
    rw [hgp, ComplexPair.ext_iff]
    dsimp only [ComplexPair.mul, rot345]
    have hdivmul : ∀ x y a b : F, (x / a) * (y / b) = (x * y) / (a * b) := by
      intro x y a b
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul]
      rw [mul_assoc, ← mul_assoc (Field.inv a) y (Field.inv b),
          mul_comm (Field.inv a) y, mul_assoc y (Field.inv a) (Field.inv b), ← mul_assoc]
    have hpow5 : (pow5 m : F) * 5 = pow5 (m + 1) := by
      change (Field.ofNat (5 ^ m) : F) * Field.ofNat 5 = Field.ofNat (5 ^ (m + 1))
      rw [ww_ofNat_mul_eq, Nat.pow_succ]
    constructor
    · rw [hdivmul, hdivmul, ← sub_div, hpow5, ofInt_sub, ofInt_mul, ofInt_mul]
      rw [mul_comm (ofInt (gaussPow34 m).1 : F) (3 : F),
          mul_comm (ofInt (gaussPow34 m).2 : F) (4 : F)]
      rfl
    · rw [hdivmul, hdivmul, ← add_div, hpow5, ofInt_add, ofInt_mul, ofInt_mul]
      rw [mul_comm (ofInt (gaussPow34 m).1 : F) (4 : F),
          mul_comm (ofInt (gaussPow34 m).2 : F) (3 : F)]
      rfl

/-- `rot345` has infinite order in `SO(2, F)`: `rot345^k ≠ 1` for every nonzero integer `k`. -/
theorem rot345_zpow_ne_one {k : Int} (hk : k ≠ 0) :
    ComplexPair.zpow (rot345 (F := F)) k ≠ ComplexPair.one := by
  cases k with
  | ofNat n =>
    have hn : 0 < n := by
      cases n with
      | zero => exact False.elim (hk rfl)
      | succ j => omega
    rw [ComplexPair.zpow, rot345_npow_eq]
    intro heq
    have him : (ofInt (gaussPow34 n).2 : F) / pow5 n = 0 :=
      (ComplexPair.ext_iff.mp heq).2
    have hmul : ((ofInt (gaussPow34 n).2 : F) / pow5 n) * pow5 n = 0 := by
      rw [him, zero_mul]
    rw [div_mul_cancel _ (pow5_ne_zero n)] at hmul
    exact ofInt_ne_zero (gaussPow34_im_ne_zero n hn) hmul
  | negSucc n =>
    have hn : 0 < n + 1 := by omega
    intro heq
    have hprod := congrArg (ComplexPair.mul (ComplexPair.npow (rot345 (F := F)) (n + 1))) heq
    rw [ComplexPair.zpow, ComplexPair.npow_mul_conj_npow _ rot345_normSq (n + 1),
        ComplexPair.mul_one] at hprod
    have hpos : ComplexPair.npow (rot345 (F := F)) (n + 1) = ComplexPair.one := hprod.symm
    rw [rot345_npow_eq] at hpos
    have him : (ofInt (gaussPow34 (n + 1)).2 : F) / pow5 (n + 1) = 0 :=
      (ComplexPair.ext_iff.mp hpos).2
    have hmul : ((ofInt (gaussPow34 (n + 1)).2 : F) / pow5 (n + 1)) * pow5 (n + 1) = 0 := by
      rw [him, zero_mul]
    rw [div_mul_cancel _ (pow5_ne_zero (n + 1))] at hmul
    exact ofInt_ne_zero (gaussPow34_im_ne_zero (n + 1) hn) hmul

/-- Distinct integer weights produce distinct eigenvalues under `rot345`:
    `m₁ ≠ m₂ → rot345^{m₁} ≠ rot345^{m₂}`. -/
theorem rot345_zpow_injective {m₁ m₂ : Int} (hne : m₁ ≠ m₂) :
    ComplexPair.zpow (rot345 (F := F)) m₁ ≠ ComplexPair.zpow (rot345 (F := F)) m₂ := by
  intro heq
  have hdiff : m₁ + (-m₂) ≠ 0 := by omega
  have h1 : ComplexPair.zpow (rot345 (F := F)) (m₁ + (-m₂)) = ComplexPair.one := by
    rw [ComplexPair.zpow_add _ rot345_normSq, heq, ← ComplexPair.zpow_add _ rot345_normSq]
    have h0 : m₂ + (-m₂) = 0 := by omega
    rw [h0]; rfl
  exact rot345_zpow_ne_one hdiff h1

/-- **Weinberg-Witten (1980) Helicity Selection Algebraic Obstruction**:
    For ANY helicity `lam : Int` with `|lam| ≥ 2` (in particular spin-2 gravitons `lam = ±2`
    and all higher spins) and ANY component of a Lorentz-covariant tensor of rank `≤ 2`
    (magnetic rotation weight `m : Int` with `|m| ≤ 2`, i.e., `m ∈ {-2, -1, 0, 1, 2}`),
    any matrix element `M = ⟨p', -λ | T_m | p, +λ⟩` (or backscattered `⟨p', λ | T_m | p, λ⟩`
    with axial angular-momentum transfer `2 λ`) transforming covariantly under axial `SO(2)`
    little-group rotations (`z^{2λ} · M = z^m · M`) MUST vanish identically: `M = 0`. -/
theorem weinberg_witten_helicity_obstruction
    (lam m : Int) (M : ComplexPair F)
    (hSpin : 2 ≤ Int.natAbs lam)
    (hRank : Int.natAbs m ≤ 2)
    (hCov : ComplexPair.mul (ComplexPair.zpow (rot345 (F := F)) (2 * lam)) M =
            ComplexPair.mul (ComplexPair.zpow (rot345 (F := F)) m) M) :
    M = ComplexPair.zero := by
  have hne : 2 * lam ≠ m := by omega
  exact ComplexPair.eigenspace_orthogonality hCov (rot345_zpow_injective hne)

/-- General `SO(2)` little-group character formulation of Weinberg-Witten:
    holds for ANY faithful family of `SO(2)` rotation characters `χ : Int → Θ → ComplexPair F`. -/
theorem weinberg_witten_general_so2 {Θ : Type w}
    (χ : Int → Θ → ComplexPair F)
    (hFaithful : ∀ k₁ k₂ : Int, k₁ ≠ k₂ → ∃ θ : Θ, χ k₁ θ ≠ χ k₂ θ)
    (lam m : Int) (M : ComplexPair F)
    (hSpin : 2 ≤ Int.natAbs lam)
    (hRank : Int.natAbs m ≤ 2)
    (hCov : ∀ θ : Θ, ComplexPair.mul (χ (2 * lam) θ) M = ComplexPair.mul (χ m θ) M) :
    M = ComplexPair.zero := by
  have hne : 2 * lam ≠ m := by omega
  rcases hFaithful (2 * lam) m hne with ⟨θ, hθ⟩
  exact ComplexPair.eigenspace_orthogonality (hCov θ) hθ

end OfIntLemmas

end WeinbergWitten

end QuantumGR
