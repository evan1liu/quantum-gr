import QuantumGR.FieldAlgebra

/-!
# QuantumGR.Ehrenfest

Exact finite-dimensional matrix algebra, Heisenberg-Schrödinger equivalence,
Liouville-von Neumann / Ehrenfest identity, and exact O(ħ²) Ehrenfest-to-geodesic
convergence bounds over any `Field` / `OrderedField`.
-/

namespace QuantumGR

/-! ## Finite-Dimensional n × n Matrix Algebra over a Field -/

/-- `n × n` matrix with entries in `F`. -/
abbrev Mat (n : Nat) (F : Type u) := Fin n → Fin n → F

section MatrixAlgebra

variable {F : Type u} [Field F] {n : Nat}

def matZero : Mat n F := fun _ _ => 0

def matOne : Mat n F := fun i j => if i = j then 1 else 0

def matAdd (A B : Mat n F) : Mat n F := fun i j => A i j + B i j

def matNeg (A : Mat n F) : Mat n F := fun i j => -A i j

def matSub (A B : Mat n F) : Mat n F := fun i j => A i j - B i j

def matSmul (c : F) (A : Mat n F) : Mat n F := fun i j => c * A i j

def matMul (A B : Mat n F) : Mat n F :=
  fun i j => finSum (fun k : Fin n => A i k * B k j)

def matTranspose (A : Mat n F) : Mat n F := fun i j => A j i

def matTrace (A : Mat n F) : F := finSum (fun i : Fin n => A i i)

/-- Matrix commutator `[A, B] = A B - B A`. -/
def comm (A B : Mat n F) : Mat n F := matSub (matMul A B) (matMul B A)

theorem matAdd_comm (A B : Mat n F) : matAdd A B = matAdd B A := by
  funext i j; exact add_comm (A i j) (B i j)

theorem matAdd_assoc (A B C : Mat n F) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact add_assoc (A i j) (B i j) (C i j)

theorem matSub_eq_add_neg (A B : Mat n F) : matSub A B = matAdd A (matNeg B) := rfl

omit [Field F] in
theorem matTranspose_transpose (A : Mat n F) : matTranspose (matTranspose A) = A := rfl

theorem matTrace_transpose (A : Mat n F) : matTrace (matTranspose A) = matTrace A := rfl

theorem matMul_assoc (A B C : Mat n F) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  have h1 : finSum (fun k => finSum (fun l => A i l * B l k) * C k j) =
            finSum (fun k => finSum (fun l => (A i l * B l k) * C k j)) := by
    apply finSum_congr
    intro k
    rw [← finSum_mul_right]
  rw [h1, finSum_swap]
  apply finSum_congr
  intro l
  rw [← finSum_mul_left]
  apply finSum_congr
  intro k
  exact mul_assoc (A i l) (B l k) (C k j)

theorem matMul_add (A B C : Mat n F) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  unfold matMul matAdd
  rw [← finSum_add]
  apply finSum_congr
  intro k
  exact left_distrib (A i k) (B k j) (C k j)

theorem matAdd_mul (A B C : Mat n F) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  unfold matMul matAdd
  rw [← finSum_add]
  apply finSum_congr
  intro k
  exact right_distrib (A i k) (B i k) (C k j)

theorem matMul_sub (A B C : Mat n F) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  unfold matMul matSub
  rw [← finSum_sub]
  apply finSum_congr
  intro k
  exact mul_sub (A i k) (B k j) (C k j)

theorem matSub_mul (A B C : Mat n F) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j
  unfold matMul matSub
  rw [← finSum_sub]
  apply finSum_congr
  intro k
  exact sub_mul (A i k) (B i k) (C k j)

theorem matSmul_mul (c : F) (A B : Mat n F) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j
  unfold matMul matSmul
  rw [← finSum_mul_left]
  apply finSum_congr
  intro k
  exact mul_assoc c (A i k) (B k j)

theorem matMul_smul (c : F) (A B : Mat n F) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  funext i j
  unfold matMul matSmul
  rw [← finSum_mul_left]
  apply finSum_congr
  intro k
  rw [← mul_assoc, mul_comm (A i k) c, mul_assoc]

theorem matTranspose_mul (A B : Mat n F) :
    matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
  funext i j
  unfold matTranspose matMul
  apply finSum_congr
  intro k
  exact mul_comm (A j k) (B k i)

/-! ### Trace & Commutator Identities -/

theorem matTrace_add (A B : Mat n F) :
    matTrace (matAdd A B) = matTrace A + matTrace B :=
  finSum_add (fun i => A i i) (fun i => B i i)

theorem matTrace_neg (A : Mat n F) :
    matTrace (matNeg A) = -matTrace A :=
  finSum_neg (fun i => A i i)

theorem matTrace_sub (A B : Mat n F) :
    matTrace (matSub A B) = matTrace A - matTrace B :=
  finSum_sub (fun i => A i i) (fun i => B i i)

theorem matTrace_smul (c : F) (A : Mat n F) :
    matTrace (matSmul c A) = c * matTrace A :=
  finSum_mul_left c (fun i => A i i)

/-- Cyclicity of trace: `Tr(A B) = Tr(B A)`. -/
theorem matTrace_mul_comm (A B : Mat n F) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [finSum_swap]
  apply finSum_congr
  intro k
  apply finSum_congr
  intro i
  exact mul_comm (A i k) (B k i)

/-- Trace of any commutator vanishes: `Tr([A, B]) = 0`. -/
theorem matTrace_comm_zero (A B : Mat n F) :
    matTrace (comm A B) = 0 := by
  unfold comm
  rw [matTrace_sub, matTrace_mul_comm A B, sub_self]

/-- Antisymmetry of commutator: `[A, B] = -[B, A]`. -/
theorem comm_antisymm (A B : Mat n F) :
    comm A B = matNeg (comm B A) := by
  funext i j
  unfold comm matNeg matSub
  exact (neg_sub (matMul B A i j) (matMul A B i j)).symm

/-- Leibniz derivation rule: `[A, B C] = [A, B] C + B [A, C]`. -/
theorem comm_leibniz (A B C : Mat n F) :
    comm A (matMul B C) = matAdd (matMul (comm A B) C) (matMul B (comm A C)) := by
  unfold comm
  rw [matSub_mul, matMul_sub]
  funext i j
  unfold matAdd matSub
  rw [matMul_assoc A B C, matMul_assoc B A C, matMul_assoc B C A]
  let X := matMul A (matMul B C) i j
  let Y := matMul B (matMul A C) i j
  let Z := matMul B (matMul C A) i j
  change X - Z = (X - Y) + (Y - Z)
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  rw [add_assoc, ← add_assoc (-Y) Y (-Z), add_left_neg, zero_add]

/-- Jacobi identity: `[A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0`. -/
theorem comm_jacobi (A B C : Mat n F) :
    matAdd (matAdd (comm A (comm B C)) (comm B (comm C A))) (comm C (comm A B)) = matZero := by
  unfold comm
  rw [matMul_sub, matSub_mul, matMul_sub, matSub_mul, matMul_sub, matSub_mul]
  funext i j
  unfold matAdd matSub matZero
  rw [matMul_assoc A B C, matMul_assoc A C B, matMul_assoc B C A,
      matMul_assoc B A C, matMul_assoc C A B, matMul_assoc C B A]
  let abc := matMul A (matMul B C) i j
  let acb := matMul A (matMul C B) i j
  let bca := matMul B (matMul C A) i j
  let bac := matMul B (matMul A C) i j
  let cab := matMul C (matMul A B) i j
  let cba := matMul C (matMul B A) i j
  change ((abc - acb) - (bca - cba) + ((bca - bac) - (cab - acb))) + ((cab - cba) - (abc - bac)) = 0
  have hcancel : ∀ u v w x y z : F,
      ((u - v) - (w - z) + ((w - x) - (y - v))) + ((y - z) - (u - x)) = 0 := by
    intro u v w x y z
    have hsplit : ∀ a b c d : F, (a - b) - (c - d) = (a - c) + (d - b) := by
      intro a b c d
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          neg_add, neg_neg]
      rw [add_assoc, ← add_assoc (-b) (-c) d, add_comm (-b) (-c), add_assoc (-c) (-b) d,
          add_comm (-b) d, ← add_assoc]
    have htele : ∀ a b c : F, (a - b) + (b - c) = a - c := by
      intro a b c
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
          ← add_assoc (-b) b (-c), add_left_neg, zero_add]
    have hpair : ∀ a b c d : F, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]
    have h12 : (u - v) - (w - z) + ((w - x) - (y - v)) = (u - y) + (z - x) := by
      rw [hsplit u v w z, hsplit w x y v, hpair, htele u w y, htele z v x]
    rw [h12]
    have h3 : (y - z) - (u - x) = (y - u) + (x - z) := hsplit y z u x
    rw [h3, hpair (u - y) (z - x) (y - u) (x - z), htele u y u, htele z x z,
        sub_self, sub_self, add_zero]
  exact hcancel abc acb bca bac cab cba

/-- Heisenberg-Schrödinger equivalence: `Tr((U ρ V) A) = Tr(ρ (V A U))`. -/
theorem expect_unitary_invariance (U ρ V A : Mat n F) :
    matTrace (matMul (matMul (matMul U ρ) V) A) =
      matTrace (matMul ρ (matMul (matMul V A) U)) := by
  calc matTrace (matMul (matMul (matMul U ρ) V) A)
      = matTrace (matMul (matMul U (matMul ρ V)) A) := by rw [matMul_assoc U ρ V]
    _ = matTrace (matMul U (matMul (matMul ρ V) A)) := by rw [matMul_assoc U (matMul ρ V) A]
    _ = matTrace (matMul (matMul (matMul ρ V) A) U) := matTrace_mul_comm U _
    _ = matTrace (matMul (matMul ρ (matMul V A)) U) := by rw [matMul_assoc ρ V A]
    _ = matTrace (matMul ρ (matMul (matMul V A) U)) := by rw [matMul_assoc ρ (matMul V A) U]

/-- Liouville-von Neumann / Ehrenfest-Heisenberg identity:
    If `ρ_dot = α [H, ρ]` (with `α = 1 / (i ħ)`), then
    `Tr(ρ_dot A) = -α Tr(ρ [H, A]) = α Tr(ρ [A, H])`. -/
theorem ehrenfest_heisenberg_identity (α : F) (H ρ ρ_dot A : Mat n F)
    (hLvN : ρ_dot = matSmul α (comm H ρ)) :
    matTrace (matMul ρ_dot A) = -(α * matTrace (matMul ρ (comm H A))) ∧
    matTrace (matMul ρ_dot A) = α * matTrace (matMul ρ (comm A H)) := by
  have hmain : matTrace (matMul ρ_dot A) = α * matTrace (matMul ρ (comm A H)) := by
    rw [hLvN, matSmul_mul, matTrace_smul]
    congr 1
    unfold comm
    rw [matSub_mul, matMul_sub, matTrace_sub, matTrace_sub]
    rw [matMul_assoc H ρ A, matTrace_mul_comm H (matMul ρ A), matMul_assoc ρ A H]
    rw [matMul_assoc ρ H A]
  refine ⟨?_, hmain⟩
  rw [hmain]
  have hneg : matTrace (matMul ρ (comm A H)) = -matTrace (matMul ρ (comm H A)) := by
    rw [comm_antisymm A H]
    have hmul : matMul ρ (matNeg (comm H A)) = matNeg (matMul ρ (comm H A)) := by
      funext i j
      unfold matMul matNeg
      rw [← finSum_neg]
      apply finSum_congr
      intro k
      exact mul_neg (ρ i k) (comm H A k j)
    rw [hmul, matTrace_neg]
  rw [hneg, mul_neg]

end MatrixAlgebra

/-! ## Ehrenfest-to-Geodesic Convergence Inequality -/

section EhrenfestGeodesic

variable {F : Type u} [OrderedField F]

/-- Expectation value of a function `f` under discrete probability weights `p`. -/
def expect {n : Nat} (p f : Fin n → F) : F :=
  finSum (fun i => p i * f i)

/-- Variance `σ² = ∑ p_i (x_i - x̄)²` of position `x` under discrete probability weights `p`. -/
def variance {n : Nat} (p x : Fin n → F) : F :=
  let xBar := expect p x
  finSum (fun i => p i * ((x i - xBar) * (x i - xBar)))

theorem variance_nonneg {n : Nat} (p x : Fin n → F) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ variance p x :=
  finSum_nonneg (fun i => mul_nonneg (hp i) (sq_nonneg _))

/-- Centered first moment vanishes: `∑ p_i (x_i - x̄) = 0`. -/
theorem expect_centered_zero {n : Nat} (p x : Fin n → F) (hsum : finSum p = 1) :
    finSum (fun i => p i * (x i - expect p x)) = 0 := by
  have h1 : finSum (fun i => p i * (x i - expect p x)) =
            finSum (fun i => p i * x i - p i * expect p x) := by
    apply finSum_congr; intro i; exact mul_sub (p i) (x i) (expect p x)
  rw [h1, finSum_sub, finSum_mul_right, hsum, one_mul]
  exact sub_self (expect p x)

/-- Exact Ehrenfest-to-geodesic residual inequality:
    If the force field `force` obeys the quadratic Taylor remainder bound
    `|force(x_i) - force(x̄) - force' · (x_i - x̄)| ≤ (C / 2) (x_i - x̄)²`,
    then `|E[force(X)] - force(E[X])| ≤ (C / 2) σ²`. -/
theorem ehrenfest_geodesic_residual_bound {n : Nat} (p x : Fin n → F)
    (force : F → F) (force' C : F)
    (hp : ∀ i, 0 ≤ p i) (hsum : finSum p = 1)
    (htaylor : ∀ i, abs (force (x i) - force (expect p x) - force' * (x i - expect p x)) ≤
      (C / 2) * ((x i - expect p x) * (x i - expect p x))) :
    abs (expect p (fun i => force (x i)) - force (expect p x)) ≤
      (C / 2) * variance p x := by
  let xBar := expect p x
  have hdiff : expect p (fun i => force (x i)) - force xBar =
      finSum (fun i => p i * (force (x i) - force xBar - force' * (x i - xBar))) := by
    have hlin : finSum (fun i => p i * (force (x i) - force xBar - force' * (x i - xBar))) =
        finSum (fun i => p i * force (x i)) -
        finSum (fun i => p i * force xBar) -
        finSum (fun i => p i * (force' * (x i - xBar))) := by
      have heq : ∀ i, p i * (force (x i) - force xBar - force' * (x i - xBar)) =
          (p i * force (x i) - p i * force xBar) - p i * (force' * (x i - xBar)) := by
        intro i; rw [mul_sub, mul_sub]
      rw [finSum_congr heq, finSum_sub, finSum_sub]
    rw [hlin]
    have hconst : finSum (fun i => p i * force xBar) = force xBar := by
      rw [finSum_mul_right, hsum, one_mul]
    have hcenter : finSum (fun i => p i * (force' * (x i - xBar))) = 0 := by
      have hcomm : ∀ i, p i * (force' * (x i - xBar)) = force' * (p i * (x i - xBar)) := by
        intro i; rw [← mul_assoc, mul_comm (p i) force', mul_assoc]
      rw [finSum_congr hcomm, finSum_mul_left, expect_centered_zero p x hsum, mul_zero]
    rw [hconst, hcenter, sub_zero]
    rfl
  rw [hdiff]
  have step1 : abs (finSum (fun i => p i * (force (x i) - force xBar - force' * (x i - xBar)))) ≤
      finSum (fun i => abs (p i * (force (x i) - force xBar - force' * (x i - xBar)))) :=
    abs_finSum_le _
  have step2 : finSum (fun i => abs (p i * (force (x i) - force xBar - force' * (x i - xBar)))) =
      finSum (fun i => p i * abs (force (x i) - force xBar - force' * (x i - xBar))) := by
    apply finSum_congr
    intro i
    rw [abs_mul, abs_of_nonneg (hp i)]
  have step3 : finSum (fun i => p i * abs (force (x i) - force xBar - force' * (x i - xBar))) ≤
      finSum (fun i => p i * ((C / 2) * ((x i - xBar) * (x i - xBar)))) := by
    apply finSum_le_finSum
    intro i
    exact mul_le_mul_of_nonneg_left (htaylor i) (hp i)
  have step4 : finSum (fun i => p i * ((C / 2) * ((x i - xBar) * (x i - xBar)))) =
      (C / 2) * variance p x := by
    unfold variance
    rw [← finSum_mul_left]
    apply finSum_congr
    intro i
    rw [← mul_assoc, mul_comm (p i) (C / 2), mul_assoc]
  rw [step2] at step1
  rw [step4] at step3
  exact le_trans step1 step3

/-- Exact `O(ħ²)` wavepacket convergence to classical geodesic acceleration:
    If `σ² ≤ κ ħ²` and `0 ≤ C`, then `|E[force(X)] - force(E[X])| ≤ (C κ / 2) ħ²`. -/
theorem ehrenfest_geodesic_hbar_sq_bound {n : Nat} (p x : Fin n → F)
    (force : F → F) (force' C κ hbar : F)
    (hp : ∀ i, 0 ≤ p i) (hsum : finSum p = 1) (hC : 0 ≤ C)
    (htaylor : ∀ i, abs (force (x i) - force (expect p x) - force' * (x i - expect p x)) ≤
      (C / 2) * ((x i - expect p x) * (x i - expect p x)))
    (hvar : variance p x ≤ κ * (hbar * hbar)) :
    abs (expect p (fun i => force (x i)) - force (expect p x)) ≤
      ((C * κ) / 2) * (hbar * hbar) := by
  have h1 := ehrenfest_geodesic_residual_bound p x force force' C hp hsum htaylor
  have hC2 : 0 ≤ C / 2 := div_nonneg hC (le_of_lt zero_lt_two)
  have h2 := mul_le_mul_of_nonneg_left hvar hC2
  have h3 : (C / 2) * (κ * (hbar * hbar)) = ((C * κ) / 2) * (hbar * hbar) := by
    rw [← mul_assoc, div_mul_eq_mul_div]
  rw [h3] at h2
  exact le_trans h1 h2

end EhrenfestGeodesic

end QuantumGR
