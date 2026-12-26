import QuantumGR.FieldAlgebra

/-!
# QuantumGR.EntropyFirstLaw

Formal verification of:
* Minimal axiomatic logarithm model `LogModel F` (only multiplicativity and `ln x ≤ x - 1`
  with equality iff `x = 1`), deriving `log 1 = 0`, `log (x⁻¹) = -log x`, `log (x / y)`,
  and the lower bound `(x - 1) / x ≤ log x`.
* Exact relative-entropy decomposition `D(p ‖ q) = Δ⟨K(q)⟩ - ΔS`.
* Klein-Gibbs inequality `D(p ‖ q) ≥ 0` and strict equality characterization
  `D(p ‖ q) = 0 ↔ p = q`.
* Unconditional Entanglement First Law upper bound `ΔS ≤ Δ⟨K⟩`.
* Exact two-sided quadratic Fisher-information / Hollands-Wald canonical energy bound
  `0 ≤ Δ⟨K⟩ - ΔS ≤ ε² ∑ δ_i² / q_i`.
-/

namespace QuantumGR

/-- Minimal real-logarithm axioms on positive elements of an `OrderedField F`:
    only multiplicativity and the elementary tangent bound `log x ≤ x - 1` (equality iff `x = 1`). -/
structure LogModel (F : Type u) [OrderedField F] where
  log : F → F
  log_mul : ∀ {x y : F}, 0 < x → 0 < y → log (x * y) = log x + log y
  log_le_sub_one : ∀ {x : F}, 0 < x → log x ≤ x - 1
  log_eq_sub_one_iff : ∀ {x : F}, 0 < x → (log x = x - 1 ↔ x = 1)

namespace LogModel

variable {F : Type u} [OrderedField F] (L : LogModel F)

theorem log_one : L.log 1 = 0 := by
  have h := (L.log_eq_sub_one_iff zero_lt_one).mpr rfl
  rw [sub_self] at h
  exact h

theorem log_inv {x : F} (hx : 0 < x) : L.log (Field.inv x) = -L.log x := by
  have h1 : L.log (x * Field.inv x) = L.log x + L.log (Field.inv x) :=
    L.log_mul hx (inv_pos hx)
  rw [mul_inv_cancel (ne_of_gt hx), L.log_one] at h1
  exact (neg_eq_of_add_eq_zero h1.symm).symm

theorem log_div {x y : F} (hx : 0 < x) (hy : 0 < y) :
    L.log (x / y) = L.log x - L.log y := by
  rw [div_eq_mul_inv, L.log_mul hx (inv_pos hy), L.log_inv hy, sub_eq_add_neg]

/-- Elementary lower bound `(x - 1) / x ≤ log x` derived directly by applying `log_le_sub_one` to `x⁻¹`. -/
theorem sub_one_div_le_log {x : F} (hx : 0 < x) : (x - 1) / x ≤ L.log x := by
  have hinv := L.log_le_sub_one (inv_pos hx)
  rw [L.log_inv hx] at hinv
  have hneg := neg_le_neg hinv
  rw [neg_neg, neg_sub] at hneg
  have heq : (x - 1) / x = 1 - Field.inv x := by
    rw [sub_div, div_self (ne_of_gt hx), one_div]
  rw [heq]
  exact hneg

end LogModel

/-! ## Entropy, Modular Hamiltonian, and Quantum Relative Entropy (Diagonal Basis) -/

section EntropyDefinitions

variable {F : Type u} [OrderedField F]

/-- Shannon / diagonal von Neumann entropy `S(p) = -∑ p_i ln p_i`. -/
def shannonEntropy (L : LogModel F) {n : Nat} (p : Fin n → F) : F :=
  -finSum (fun i => p i * L.log (p i))

/-- Modular Hamiltonian `K(q)_i = -ln q_i` of a reference state `q`. -/
def modularHam (L : LogModel F) {n : Nat} (q : Fin n → F) (i : Fin n) : F :=
  -L.log (q i)

/-- Modular Hamiltonian expectation value `⟨K(q)⟩_p = ∑ p_i K(q)_i`. -/
def modularExpect (L : LogModel F) {n : Nat} (p q : Fin n → F) : F :=
  finSum (fun i => p i * modularHam L q i)

/-- Quantum relative entropy (KL divergence) `D(p ‖ q) = ∑ p_i (ln p_i - ln q_i)`. -/
def relEntropy (L : LogModel F) {n : Nat} (p q : Fin n → F) : F :=
  finSum (fun i => p i * (L.log (p i) - L.log (q i)))

theorem modularExpect_self (L : LogModel F) {n : Nat} (q : Fin n → F) :
    modularExpect L q q = shannonEntropy L q := by
  unfold modularExpect modularHam shannonEntropy
  rw [← finSum_neg]
  apply finSum_congr
  intro i
  exact mul_neg (q i) (L.log (q i))

/-- Exact identity `D(p ‖ q) = (⟨K(q)⟩_p - ⟨K(q)⟩_q) - (S(p) - S(q))`. -/
theorem relative_entropy_eq_modular_minus_entropy (L : LogModel F) {n : Nat}
    (p q : Fin n → F) :
    relEntropy L p q =
      (modularExpect L p q - modularExpect L q q) - (shannonEntropy L p - shannonEntropy L q) := by
  rw [modularExpect_self]
  have hcancel : ∀ a b c : F, (a - b) - (c - b) = a - c := by
    intro a b c
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    rw [add_assoc, ← add_assoc (-b) (-c) b, add_comm (-b) (-c), add_assoc (-c) (-b) b,
        add_left_neg, add_zero, ← sub_eq_add_neg]
  rw [hcancel]
  unfold relEntropy modularExpect modularHam shannonEntropy
  rw [sub_eq_add_neg, neg_neg, ← finSum_add]
  apply finSum_congr
  intro i
  rw [mul_neg, mul_sub, sub_eq_add_neg, add_comm]

/-- Pointwise non-negativity of the Gibbs integrand `p_i (ln p_i - ln q_i) - (p_i - q_i) ≥ 0`. -/
private theorem gibbs_term_nonneg (L : LogModel F) {pi qi : F}
    (hpi : 0 < pi) (hqi : 0 < qi) :
    0 ≤ pi * (L.log pi - L.log qi) - (pi - qi) := by
  have hqp : 0 < qi / pi := div_pos hqi hpi
  have hlog : L.log (qi / pi) ≤ qi / pi - 1 := L.log_le_sub_one hqp
  rw [L.log_div hqi hpi] at hlog
  have hmul : pi * (L.log qi - L.log pi) ≤ pi * (qi / pi - 1) :=
    mul_le_mul_of_nonneg_left hlog (le_of_lt hpi)
  have hrhs : pi * (qi / pi - 1) = qi - pi := by
    rw [mul_sub, mul_div_cancel_left qi (ne_of_gt hpi), mul_one]
  rw [hrhs] at hmul
  have hlhs : pi * (L.log qi - L.log pi) = -(pi * (L.log pi - L.log qi)) := by
    rw [← neg_sub (L.log pi) (L.log qi), mul_neg]
  rw [hlhs] at hmul
  have hneg := neg_le_neg hmul
  rw [neg_neg, neg_sub] at hneg
  exact sub_nonneg.mpr hneg

/-- Klein-Gibbs inequality: quantum relative entropy is non-negative `D(p ‖ q) ≥ 0`. -/
theorem klein_gibbs_nonneg (L : LogModel F) {n : Nat} (p q : Fin n → F)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsum_p : finSum p = 1) (hsum_q : finSum q = 1) :
    0 ≤ relEntropy L p q := by
  have hrewrite : relEntropy L p q =
      finSum (fun i => p i * (L.log (p i) - L.log (q i)) - (p i - q i)) := by
    unfold relEntropy
    rw [finSum_sub, finSum_sub, hsum_p, hsum_q, sub_self, sub_zero]
  rw [hrewrite]
  exact finSum_nonneg (fun i => gibbs_term_nonneg L (hp i) (hq i))

/-- Strict positivity / equality characterization of Klein-Gibbs:
    `D(p ‖ q) = 0 ↔ ∀ i, p_i = q_i`. -/
theorem klein_gibbs_eq_zero_iff (L : LogModel F) {n : Nat} (p q : Fin n → F)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsum_p : finSum p = 1) (hsum_q : finSum q = 1) :
    relEntropy L p q = 0 ↔ ∀ i, p i = q i := by
  have hrewrite : relEntropy L p q =
      finSum (fun i => p i * (L.log (p i) - L.log (q i)) - (p i - q i)) := by
    unfold relEntropy
    rw [finSum_sub, finSum_sub, hsum_p, hsum_q, sub_self, sub_zero]
  rw [hrewrite, finSum_eq_zero_iff_of_nonneg (fun i => gibbs_term_nonneg L (hp i) (hq i))]
  constructor
  · intro hall i
    have hi := hall i
    have hpi : 0 < p i := hp i
    have hqi : 0 < q i := hq i
    have hqp : 0 < q i / p i := div_pos hqi hpi
    have hpi_ne : p i ≠ 0 := ne_of_gt hpi
    have hlog_eq : L.log (q i / p i) = q i / p i - 1 := by
      apply mul_left_cancel hpi_ne
      rw [L.log_div hqi hpi, mul_sub (p i) (q i / p i) 1, mul_div_cancel_left (q i) hpi_ne, mul_one]
      have heq : p i * (L.log (p i) - L.log (q i)) = p i - q i := sub_eq_zero_iff.mp hi
      have hneg : -(p i * (L.log (p i) - L.log (q i))) = -(p i - q i) :=
        congrArg Neg.neg heq
      rw [neg_sub] at hneg
      rw [← hneg, ← mul_neg, neg_sub]
    have hratio : q i / p i = 1 := (L.log_eq_sub_one_iff hqp).mp hlog_eq
    have hmul : (q i / p i) * p i = 1 * p i := congrArg (· * p i) hratio
    rw [div_mul_cancel (q i) hpi_ne, one_mul] at hmul
    exact hmul.symm
  · intro hall i
    rw [hall i, sub_self, mul_zero, sub_self, sub_self]

/-- Unconditional Entanglement First Law upper bound:
    `ΔS ≤ Δ⟨K(q)⟩` for ALL finite state perturbations `p` around `q`. -/
theorem entanglement_first_law_upper_bound (L : LogModel F) {n : Nat} (p q : Fin n → F)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsum_p : finSum p = 1) (hsum_q : finSum q = 1) :
    shannonEntropy L p - shannonEntropy L q ≤ modularExpect L p q - modularExpect L q q := by
  have hnn := klein_gibbs_nonneg L p q hp hq hsum_p hsum_q
  rw [relative_entropy_eq_modular_minus_entropy] at hnn
  exact sub_nonneg.mp hnn

/-- Exact two-sided quadratic Fisher-information / Hollands-Wald canonical energy bound:
    For any perturbation `p_i = q_i + ε δ_i > 0` with `∑ δ_i = 0`,
    `0 ≤ Δ⟨K(q)⟩ - ΔS ≤ ε² ∑ (δ_i² / q_i)`,
    simultaneously establishing the Entanglement First Law `δS = δ⟨K⟩` at `O(ε)`
    and non-negative quadratic canonical energy `O(ε²)`. -/
theorem entanglement_first_law_quadratic_bound (L : LogModel F) {n : Nat}
    (q δ : Fin n → F) (ε : F)
    (hq : ∀ i, 0 < q i) (hsum_q : finSum q = 1) (hsum_δ : finSum δ = 0)
    (hp : ∀ i, 0 < q i + ε * δ i) :
    let p := fun i => q i + ε * δ i
    0 ≤ (modularExpect L p q - modularExpect L q q) - (shannonEntropy L p - shannonEntropy L q) ∧
    (modularExpect L p q - modularExpect L q q) - (shannonEntropy L p - shannonEntropy L q) ≤
      (ε * ε) * finSum (fun i => (δ i * δ i) / q i) := by
  intro p
  have hsum_p : finSum p = 1 := by
    show finSum (fun i => q i + ε * δ i) = 1
    rw [finSum_add, finSum_mul_left, hsum_q, hsum_δ, mul_zero, add_zero]
  rw [← relative_entropy_eq_modular_minus_entropy]
  refine ⟨klein_gibbs_nonneg L p q hp hq hsum_p hsum_q, ?_⟩
  have hterm : ∀ i, p i * (L.log (p i) - L.log (q i)) ≤
      ε * δ i + (ε * ε) * ((δ i * δ i) / q i) := by
    intro i
    have hpi : 0 < p i := hp i
    have hqi : 0 < q i := hq i
    have hqi_ne : q i ≠ 0 := ne_of_gt hqi
    have hlog : L.log (p i) - L.log (q i) ≤ (ε * δ i) / q i := by
      rw [← L.log_div hpi hqi]
      have hle := L.log_le_sub_one (div_pos hpi hqi)
      have hratio : p i / q i - 1 = (ε * δ i) / q i := by
        show (q i + ε * δ i) / q i - 1 = (ε * δ i) / q i
        rw [add_div, div_self hqi_ne, add_comm, add_sub_cancel]
      rw [hratio] at hle
      exact hle
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpi)
    have hrhs : p i * ((ε * δ i) / q i) = ε * δ i + (ε * ε) * ((δ i * δ i) / q i) := by
      show (q i + ε * δ i) * ((ε * δ i) / q i) = ε * δ i + (ε * ε) * ((δ i * δ i) / q i)
      rw [right_distrib, mul_div_cancel_left (ε * δ i) hqi_ne]
      congr 1
      rw [mul_div_assoc, mul_div_assoc]
      congr 1
      calc (ε * δ i) * (ε * δ i)
          = ε * (δ i * (ε * δ i)) := mul_assoc _ _ _
        _ = ε * ((δ i * ε) * δ i) := by rw [← mul_assoc (δ i) ε (δ i)]
        _ = ε * ((ε * δ i) * δ i) := by rw [mul_comm (δ i) ε]
        _ = ε * (ε * (δ i * δ i)) := by rw [mul_assoc ε (δ i) (δ i)]
        _ = (ε * ε) * (δ i * δ i) := (mul_assoc _ _ _).symm
    rw [hrhs] at hmul
    exact hmul
  calc relEntropy L p q
      = finSum (fun i => p i * (L.log (p i) - L.log (q i))) := rfl
    _ ≤ finSum (fun i => ε * δ i + (ε * ε) * ((δ i * δ i) / q i)) := finSum_le_finSum hterm
    _ = finSum (fun i => ε * δ i) + finSum (fun i => (ε * ε) * ((δ i * δ i) / q i)) :=
        finSum_add _ _
    _ = ε * finSum δ + (ε * ε) * finSum (fun i => (δ i * δ i) / q i) := by
        rw [finSum_mul_left, finSum_mul_left]
    _ = (ε * ε) * finSum (fun i => (δ i * δ i) / q i) := by
        rw [hsum_δ, mul_zero, zero_add]

end EntropyDefinitions

end QuantumGR
