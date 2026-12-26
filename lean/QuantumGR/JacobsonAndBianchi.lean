import QuantumGR.FieldAlgebra
import QuantumGR.WeinbergWitten

/-!
# QuantumGR.JacobsonAndBianchi

Formal verification of foundational theorems in emergent gravity (re-exporting
`QuantumGR.WeinbergWitten` for the Weinberg-Witten spin-2 helicity obstruction):
1. **Jacobson Null-Cone Lemma (`jacobson_null_cone_tensor`)**:
   In 3+1D Minkowski tangent space (`η = diag(-1, 1, 1, 1)`), any symmetric tensor
   `E_{μν}` annihilating all null vectors `k` (`E_{μν} k^μ k^ν = 0`) MUST be proportional
   to the metric: `E_{μν} = φ η_{μν}` with `φ = -E_{00}`. Proved purely over any
   `OrderedField F` using 9 exact integer null vectors (including Pythagorean triples).
2. **Bianchi Conservation ⟹ Constant Cosmological Constant (`bianchi_implies_const_lambda`)**:
   Using a linear metric-compatible covariant derivative `∇_μ`, `G_{μν} + φ η_{μν} = κ T_{μν}`
   with `div(G) = 0` and `div(T) = 0` forces `∇_ν φ = 0` for all `ν ∈ Fin 4`.
3. **Discrete Graph Conservation / Gauss-Bonnet Flux Cancellation (`discrete_divergence_sum_zero`)**:
   For any antisymmetric edge flux `J(i, j) = -J(j, i)` on `Fin n`, `∑_i ∑_j J(i, j) = 0`.
4. **Weinberg-Witten Helicity Selection Algebraic Obstruction** (via `QuantumGR.WeinbergWitten`).
-/

namespace QuantumGR

/-! ## 1. Jacobson Null-Cone Lemma in 3+1D Minkowski Space -/

section JacobsonNullCone

variable {F : Type u} [OrderedField F]

/-- 3+1D Minkowski metric `η = diag(-1, 1, 1, 1)`. -/
def minkowskiEta (μ ν : Fin 4) : F :=
  if μ = ν then
    if μ = ⟨0, by omega⟩ then -1 else 1
  else 0

/-- Null vector condition `-k₀² + k₁² + k₂² + k₃² = 0` in 3+1D Minkowski space. -/
def isNull (k : Fin 4 → F) : Prop :=
  -(k ⟨0, by omega⟩ * k ⟨0, by omega⟩) +
    k ⟨1, by omega⟩ * k ⟨1, by omega⟩ +
    k ⟨2, by omega⟩ * k ⟨2, by omega⟩ +
    k ⟨3, by omega⟩ * k ⟨3, by omega⟩ = 0

/-- Quadratic form `E_{μν} k^μ k^ν`. -/
def quadForm4 (E : Fin 4 → Fin 4 → F) (k : Fin 4 → F) : F :=
  finSum (fun μ : Fin 4 => finSum (fun ν : Fin 4 => E μ ν * k μ * k ν))

private theorem finSum4_expand (f : Fin 4 → F) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  simp only [finSum_succ, finSum_zero_n, zero_add]
  rfl

theorem isNull_iff_quadForm4 (k : Fin 4 → F) :
    isNull k ↔ quadForm4 minkowskiEta k = 0 := by
  unfold isNull quadForm4
  rw [finSum4_expand]
  simp only [finSum4_expand, minkowskiEta]
  simp only [↓reduceIte,
    show (⟨0, by omega⟩ : Fin 4) ≠ ⟨1, by omega⟩ by decide,
    show (⟨0, by omega⟩ : Fin 4) ≠ ⟨2, by omega⟩ by decide,
    show (⟨0, by omega⟩ : Fin 4) ≠ ⟨3, by omega⟩ by decide,
    show (⟨1, by omega⟩ : Fin 4) ≠ ⟨0, by omega⟩ by decide,
    show (⟨1, by omega⟩ : Fin 4) ≠ ⟨2, by omega⟩ by decide,
    show (⟨1, by omega⟩ : Fin 4) ≠ ⟨3, by omega⟩ by decide,
    show (⟨2, by omega⟩ : Fin 4) ≠ ⟨0, by omega⟩ by decide,
    show (⟨2, by omega⟩ : Fin 4) ≠ ⟨1, by omega⟩ by decide,
    show (⟨2, by omega⟩ : Fin 4) ≠ ⟨3, by omega⟩ by decide,
    show (⟨3, by omega⟩ : Fin 4) ≠ ⟨0, by omega⟩ by decide,
    show (⟨3, by omega⟩ : Fin 4) ≠ ⟨1, by omega⟩ by decide,
    show (⟨3, by omega⟩ : Fin 4) ≠ ⟨2, by omega⟩ by decide,
    zero_mul, add_zero, zero_add, one_mul, neg_mul]

private def vec4 (k0 k1 k2 k3 : F) : Fin 4 → F
  | ⟨0, _⟩ => k0
  | ⟨1, _⟩ => k1
  | ⟨2, _⟩ => k2
  | ⟨3, _⟩ => k3

private theorem quadForm4_vec4 (E : Fin 4 → Fin 4 → F) (hSymm : ∀ μ ν, E μ ν = E ν μ)
    (k0 k1 k2 k3 : F) :
    quadForm4 E (vec4 k0 k1 k2 k3) =
      (E ⟨0, by omega⟩ ⟨0, by omega⟩ * k0 * k0 +
       E ⟨0, by omega⟩ ⟨1, by omega⟩ * k0 * k1 +
       E ⟨0, by omega⟩ ⟨2, by omega⟩ * k0 * k2 +
       E ⟨0, by omega⟩ ⟨3, by omega⟩ * k0 * k3) +
      (E ⟨0, by omega⟩ ⟨1, by omega⟩ * k1 * k0 +
       E ⟨1, by omega⟩ ⟨1, by omega⟩ * k1 * k1 +
       E ⟨1, by omega⟩ ⟨2, by omega⟩ * k1 * k2 +
       E ⟨1, by omega⟩ ⟨3, by omega⟩ * k1 * k3) +
      (E ⟨0, by omega⟩ ⟨2, by omega⟩ * k2 * k0 +
       E ⟨1, by omega⟩ ⟨2, by omega⟩ * k2 * k1 +
       E ⟨2, by omega⟩ ⟨2, by omega⟩ * k2 * k2 +
       E ⟨2, by omega⟩ ⟨3, by omega⟩ * k2 * k3) +
      (E ⟨0, by omega⟩ ⟨3, by omega⟩ * k3 * k0 +
       E ⟨1, by omega⟩ ⟨3, by omega⟩ * k3 * k1 +
       E ⟨2, by omega⟩ ⟨3, by omega⟩ * k3 * k2 +
       E ⟨3, by omega⟩ ⟨3, by omega⟩ * k3 * k3) := by
  unfold quadForm4
  rw [finSum4_expand]
  simp only [finSum4_expand, vec4]
  rw [hSymm ⟨1, by omega⟩ ⟨0, by omega⟩,
      hSymm ⟨2, by omega⟩ ⟨0, by omega⟩,
      hSymm ⟨2, by omega⟩ ⟨1, by omega⟩,
      hSymm ⟨3, by omega⟩ ⟨0, by omega⟩,
      hSymm ⟨3, by omega⟩ ⟨1, by omega⟩,
      hSymm ⟨3, by omega⟩ ⟨2, by omega⟩]

private theorem field_eq_zero_of_add_self {a : F} (h : a + a = 0) : a = 0 := by
  have h2 : (2 : F) * a = 0 := by
    rw [two_eq_one_add_one, right_distrib, one_mul]; exact h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private theorem field_two_eq_pair {a b : F}
    (hp : a + b + (b + c) = 0) (hm : a + (-b) + (-b + c) = 0) :
    a + c = 0 ∧ b = 0 := by
  have hadd : (a + b + (b + c)) + (a + (-b) + (-b + c)) = 0 := by
    rw [hp, hm, add_zero]
  have hcancel_add : (a + b + (b + c)) + (a + (-b) + (-b + c)) = (a + c) + (a + c) := by
    have h1 : a + b + (b + c) = (a + c) + (b + b) := by
      rw [add_assoc a b (b + c), ← add_assoc b b c, add_comm (b + b) c, ← add_assoc a c (b + b)]
    have h2 : a + (-b) + (-b + c) = (a + c) + (-b + -b) := by
      rw [add_assoc a (-b) (-b + c), ← add_assoc (-b) (-b) c, add_comm (-b + -b) c,
          ← add_assoc a c (-b + -b)]
    rw [h1, h2]
    rw [add_assoc (a + c) (b + b), ← add_assoc (b + b) (a + c), add_comm (b + b) (a + c),
        add_assoc (a + c) (b + b), ← neg_add b b, add_right_neg, add_zero, ← add_assoc]
  rw [hcancel_add] at hadd
  have hac : a + c = 0 := field_eq_zero_of_add_self hadd
  have hbb : b + b = 0 := by
    have h1 : a + b + (b + c) = (a + c) + (b + b) := by
      rw [add_assoc a b (b + c), ← add_assoc b b c, add_comm (b + b) c, ← add_assoc a c (b + b)]
    rw [h1, hac, zero_add] at hp
    exact hp
  exact ⟨hac, field_eq_zero_of_add_self hbb⟩

private theorem ofNat_add_eq (a b : Nat) :
    (Field.ofNat a : F) + Field.ofNat b = Field.ofNat (a + b) := by
  induction b with
  | zero => change Field.ofNat a + 0 = Field.ofNat a; exact add_zero _
  | succ j ihj =>
    rw [ofNat_add_one, ← add_assoc, ihj, ← ofNat_add_one]
    rfl

private theorem ofNat_mul_eq (m n : Nat) :
    (Field.ofNat m : F) * Field.ofNat n = Field.ofNat (m * n) := by
  induction m with
  | zero => rw [Nat.zero_mul]; exact zero_mul _
  | succ k ih =>
    rw [ofNat_add_one, right_distrib, one_mul, ih, ofNat_add_eq, Nat.succ_mul]

private theorem pythagorean_25_9_16 :
    -(5 * 5 : F) + 3 * 3 + 4 * 4 = 0 := by
  change -(Field.ofNat 5 * Field.ofNat 5) + Field.ofNat 3 * Field.ofNat 3 +
         Field.ofNat 4 * Field.ofNat 4 = 0
  rw [ofNat_mul_eq 5 5, ofNat_mul_eq 3 3, ofNat_mul_eq 4 4, add_assoc, ofNat_add_eq 9 16]
  exact add_left_neg (Field.ofNat 25)

private theorem pythagorean_offdiag_zero {e00 eij : F}
    (h : e00 * 5 * 5 + ((-e00) * 3 * 3 + eij * 3 * 4) + (eij * 4 * 3 + (-e00) * 4 * 4) = 0) :
    eij = 0 := by
  have h55 : (5 : F) * 5 = Field.ofNat 25 := ofNat_mul_eq 5 5
  have h33 : (3 : F) * 3 = Field.ofNat 9 := ofNat_mul_eq 3 3
  have h44 : (4 : F) * 4 = Field.ofNat 16 := ofNat_mul_eq 4 4
  have h34 : (3 : F) * 4 = Field.ofNat 12 := ofNat_mul_eq 3 4
  have h43 : (4 : F) * 3 = Field.ofNat 12 := ofNat_mul_eq 4 3
  have h12 : (Field.ofNat 12 : F) + Field.ofNat 12 = Field.ofNat 24 := ofNat_add_eq 12 12
  have h916 : (Field.ofNat 9 : F) + Field.ofNat 16 = Field.ofNat 25 := ofNat_add_eq 9 16
  rw [mul_assoc e00 5 5, h55, mul_assoc (-e00) 3 3, h33, mul_assoc (-e00) 4 4, h44,
      mul_assoc eij 3 4, h34, mul_assoc eij 4 3, h43] at h
  have hsimp :
      e00 * Field.ofNat 25 + ((-e00) * Field.ofNat 9 + eij * Field.ofNat 12) +
        (eij * Field.ofNat 12 + (-e00) * Field.ofNat 16) =
      eij * Field.ofNat 24 := by
    rw [neg_mul, neg_mul]
    have hdiag : e00 * Field.ofNat 25 + (-(e00 * Field.ofNat 9) + -(e00 * Field.ofNat 16)) = 0 := by
      rw [← neg_add, ← left_distrib, h916, add_right_neg]
    have hoff : eij * Field.ofNat 12 + eij * Field.ofNat 12 = eij * Field.ofNat 24 := by
      rw [← left_distrib, h12]
    let A := e00 * Field.ofNat 25
    let B := -(e00 * Field.ofNat 9)
    let C := -(e00 * Field.ofNat 16)
    let D := eij * Field.ofNat 12
    change A + (B + D) + (D + C) = eij * Field.ofNat 24
    have hrearr : A + (B + D) + (D + C) = (A + (B + C)) + (D + D) := by
      rw [add_assoc A (B + D) (D + C), add_assoc B D (D + C), ← add_assoc D D C,
          add_comm (D + D) C, ← add_assoc B C (D + D), ← add_assoc A (B + C) (D + D)]
    rw [hrearr, hdiag, zero_add, hoff]
  rw [hsimp] at h
  exact (mul_eq_zero.mp h).resolve_right (ofNat_ne_zero (by omega))

/-- **Jacobson Null-Cone Lemma in 3+1D Minkowski Space**:
    Any symmetric `4 × 4` tensor `E` over an `OrderedField F` that annihilates all
    Minkowski null vectors (`E_{μν} k^μ k^ν = 0` whenever `-k₀² + k₁² + k₂² + k₃² = 0`)
    satisfies `E_{μν} = (-E_{00}) η_{μν}`. -/
theorem jacobson_null_cone_tensor (E : Fin 4 → Fin 4 → F)
    (hSymm : ∀ μ ν, E μ ν = E ν μ)
    (hNull : ∀ k : Fin 4 → F, isNull k → quadForm4 E k = 0) :
    ∀ μ ν : Fin 4, E μ ν = (-E ⟨0, by omega⟩ ⟨0, by omega⟩) * minkowskiEta μ ν := by
  let i0 : Fin 4 := ⟨0, by omega⟩
  let i1 : Fin 4 := ⟨1, by omega⟩
  let i2 : Fin 4 := ⟨2, by omega⟩
  let i3 : Fin 4 := ⟨3, by omega⟩
  -- Axis 1: k = (1, ±1, 0, 0)
  have h1p : E i0 i0 + E i0 i1 + (E i0 i1 + E i1 i1) = 0 := by
    have hk := hNull (vec4 1 1 0 0) (by
      unfold isNull vec4
      rw [one_mul, zero_mul, add_zero, add_zero, add_left_neg])
    rw [quadForm4_vec4 E hSymm] at hk
    simpa only [mul_zero, zero_mul, add_zero, zero_add, mul_one] using hk
  have h1m : E i0 i0 + (-E i0 i1) + (-E i0 i1 + E i1 i1) = 0 := by
    have hk := hNull (vec4 1 (-1) 0 0) (by
      unfold isNull vec4
      rw [one_mul, neg_mul_neg, one_mul, zero_mul, add_zero, add_zero, add_left_neg])
    rw [quadForm4_vec4 E hSymm] at hk
    simpa only [mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg, neg_mul, neg_neg, neg_zero] using hk
  have ⟨hd1, h01⟩ := field_two_eq_pair h1p h1m
  have h11 : E i1 i1 = -E i0 i0 := (neg_eq_of_add_eq_zero hd1).symm
  -- Axis 2: k = (1, 0, ±1, 0)
  have h2p : E i0 i0 + E i0 i2 + (E i0 i2 + E i2 i2) = 0 := by
    have hk := hNull (vec4 1 0 1 0) (by
      unfold isNull vec4
      rw [one_mul, zero_mul, add_zero, add_zero, add_left_neg])
    rw [quadForm4_vec4 E hSymm] at hk
    simpa only [mul_zero, zero_mul, add_zero, zero_add, mul_one] using hk
  have h2m : E i0 i0 + (-E i0 i2) + (-E i0 i2 + E i2 i2) = 0 := by
    have hk := hNull (vec4 1 0 (-1) 0) (by
      unfold isNull vec4
      rw [one_mul, neg_mul_neg, one_mul, zero_mul, add_zero, add_zero, add_left_neg])
    rw [quadForm4_vec4 E hSymm] at hk
    simpa only [mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg, neg_mul, neg_neg, neg_zero] using hk
  have ⟨hd2, h02⟩ := field_two_eq_pair h2p h2m
  have h22 : E i2 i2 = -E i0 i0 := (neg_eq_of_add_eq_zero hd2).symm
  -- Axis 3: k = (1, 0, 0, ±1)
  have h3p : E i0 i0 + E i0 i3 + (E i0 i3 + E i3 i3) = 0 := by
    have hk := hNull (vec4 1 0 0 1) (by
      unfold isNull vec4
      rw [one_mul, zero_mul, add_zero, add_zero, add_left_neg])
    rw [quadForm4_vec4 E hSymm] at hk
    simpa only [mul_zero, zero_mul, add_zero, zero_add, mul_one] using hk
  have h3m : E i0 i0 + (-E i0 i3) + (-E i0 i3 + E i3 i3) = 0 := by
    have hk := hNull (vec4 1 0 0 (-1)) (by
      unfold isNull vec4
      rw [one_mul, neg_mul_neg, one_mul, zero_mul, add_zero, add_zero, add_left_neg])
    rw [quadForm4_vec4 E hSymm] at hk
    simpa only [mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg, neg_mul, neg_neg, neg_zero] using hk
  have ⟨hd3, h03⟩ := field_two_eq_pair h3p h3m
  have h33 : E i3 i3 = -E i0 i0 := (neg_eq_of_add_eq_zero hd3).symm
  -- Spatial off-diagonals via Pythagorean triples (5,3,4,0), (5,3,0,4), (5,0,3,4)
  have h12 : E i1 i2 = 0 := by
    have hk := hNull (vec4 5 3 4 0) (by
      unfold isNull vec4
      rw [zero_mul, add_zero]
      exact pythagorean_25_9_16)
    rw [quadForm4_vec4 E hSymm] at hk
    rw [h01, h02, h03, h11, h22] at hk
    simp only [zero_mul, mul_zero, add_zero, zero_add] at hk
    exact pythagorean_offdiag_zero hk
  have h13 : E i1 i3 = 0 := by
    have hk := hNull (vec4 5 3 0 4) (by
      unfold isNull vec4
      rw [zero_mul, add_zero]
      exact pythagorean_25_9_16)
    rw [quadForm4_vec4 E hSymm] at hk
    rw [h01, h02, h03, h11, h33] at hk
    simp only [zero_mul, mul_zero, add_zero, zero_add] at hk
    exact pythagorean_offdiag_zero hk
  have h23 : E i2 i3 = 0 := by
    have hk := hNull (vec4 5 0 3 4) (by
      unfold isNull vec4
      rw [zero_mul, add_zero]
      exact pythagorean_25_9_16)
    rw [quadForm4_vec4 E hSymm] at hk
    rw [h01, h02, h03, h22, h33] at hk
    simp only [zero_mul, mul_zero, add_zero, zero_add] at hk
    exact pythagorean_offdiag_zero hk
  -- Assemble all 16 components
  intro μ ν
  rcases μ with ⟨m, hm⟩
  rcases ν with ⟨k, hk⟩
  have hm4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hm4 with rfl | rfl | rfl | rfl <;> rcases hk4 with rfl | rfl | rfl | rfl
  · simp [minkowskiEta, mul_neg, mul_one, neg_neg]
  · simp [minkowskiEta, mul_zero]; exact h01
  · simp [minkowskiEta, mul_zero]; exact h02
  · simp [minkowskiEta, mul_zero]; exact h03
  · simp [minkowskiEta, mul_zero]; rw [hSymm]; exact h01
  · simp [minkowskiEta, mul_one]; exact h11
  · simp [minkowskiEta, mul_zero]; exact h12
  · simp [minkowskiEta, mul_zero]; exact h13
  · simp [minkowskiEta, mul_zero]; rw [hSymm]; exact h02
  · simp [minkowskiEta, mul_zero]; rw [hSymm]; exact h12
  · simp [minkowskiEta, mul_one]; exact h22
  · simp [minkowskiEta, mul_zero]; exact h23
  · simp [minkowskiEta, mul_zero]; rw [hSymm]; exact h03
  · simp [minkowskiEta, mul_zero]; rw [hSymm]; exact h13
  · simp [minkowskiEta, mul_zero]; rw [hSymm]; exact h23
  · simp [minkowskiEta, mul_one]; exact h33

end JacobsonNullCone

/-! ## 2. Bianchi Conservation ⟹ Constant Cosmological Constant -/

section BianchiConservation

/-- Abstract linear, metric-compatible covariant derivative `∇_μ` acting on scalar fields
    and `(0,2)`-tensor fields over a spacetime point set `P`. -/
structure CovariantDeriv (F : Type u) [OrderedField F] (P : Type v) where
  dScalar : Fin 4 → (P → F) → (P → F)
  dTensor : Fin 4 → (Fin 4 → Fin 4 → P → F) → (Fin 4 → Fin 4 → P → F)
  dTensor_add : ∀ μ A B α β x,
    dTensor μ (fun i j p => A i j p + B i j p) α β x =
      dTensor μ A α β x + dTensor μ B α β x
  dTensor_smul : ∀ μ c A α β x,
    dTensor μ (fun i j p => c * A i j p) α β x =
      c * dTensor μ A α β x
  dTensor_metric_compat : ∀ μ (φ : P → F) α β x,
    dTensor μ (fun i j p => φ p * minkowskiEta i j) α β x =
      dScalar μ φ x * minkowskiEta α β

variable {F : Type u} [OrderedField F] {P : Type v}

/-- Covariant divergence `div(A)_ν = η^{μα} (∇_μ A)_{αν}` in 3+1D Minkowski tangent coordinates. -/
def tensorDiv (D : CovariantDeriv F P) (A : Fin 4 → Fin 4 → P → F) (ν : Fin 4) (x : P) : F :=
  finSum (fun μ : Fin 4 =>
    finSum (fun α : Fin 4 => minkowskiEta μ α * D.dTensor μ A α ν x))

private theorem eta_sq_kronecker (μ ν : Fin 4) :
    finSum (fun α : Fin 4 => (minkowskiEta μ α : F) * minkowskiEta α ν) =
      if μ = ν then 1 else 0 := by
  rw [finSum4_expand]
  rcases μ with ⟨m, hm⟩
  rcases ν with ⟨k, hk⟩
  have hm4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hm4 with rfl | rfl | rfl | rfl <;> rcases hk4 with rfl | rfl | rfl | rfl <;>
    simp [minkowskiEta, zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_mul_neg]

theorem tensorDiv_add (D : CovariantDeriv F P) (A B : Fin 4 → Fin 4 → P → F)
    (ν : Fin 4) (x : P) :
    tensorDiv D (fun i j p => A i j p + B i j p) ν x =
      tensorDiv D A ν x + tensorDiv D B ν x := by
  unfold tensorDiv
  rw [← finSum_add]
  apply finSum_congr; intro μ
  rw [← finSum_add]
  apply finSum_congr; intro α
  rw [D.dTensor_add, left_distrib]

theorem tensorDiv_smul (D : CovariantDeriv F P) (c : F) (A : Fin 4 → Fin 4 → P → F)
    (ν : Fin 4) (x : P) :
    tensorDiv D (fun i j p => c * A i j p) ν x = c * tensorDiv D A ν x := by
  unfold tensorDiv
  rw [← finSum_mul_left]
  apply finSum_congr; intro μ
  rw [← finSum_mul_left]
  apply finSum_congr; intro α
  rw [D.dTensor_smul, ← mul_assoc, mul_comm (minkowskiEta μ α) c, mul_assoc]

theorem tensorDiv_scalar_metric (D : CovariantDeriv F P) (φ : P → F) (ν : Fin 4) (x : P) :
    tensorDiv D (fun i j p => φ p * minkowskiEta i j) ν x = D.dScalar ν φ x := by
  unfold tensorDiv
  have hstep : ∀ μ : Fin 4,
      finSum (fun α : Fin 4 => minkowskiEta μ α *
        D.dTensor μ (fun i j p => φ p * minkowskiEta i j) α ν x) =
      if μ = ν then D.dScalar μ φ x else 0 := by
    intro μ
    have h1 : ∀ α : Fin 4,
        minkowskiEta μ α * D.dTensor μ (fun i j p => φ p * minkowskiEta i j) α ν x =
        D.dScalar μ φ x * (minkowskiEta μ α * minkowskiEta α ν) := by
      intro α
      rw [D.dTensor_metric_compat, ← mul_assoc, mul_comm (minkowskiEta μ α) (D.dScalar μ φ x),
          mul_assoc]
    rw [finSum_congr h1, finSum_mul_left, eta_sq_kronecker]
    by_cases hμν : μ = ν
    · simp [hμν, mul_one]
    · simp [hμν, mul_zero]
  rw [finSum_congr hstep]
  have hsingle : ∀ μ : Fin 4,
      (if μ = ν then D.dScalar μ φ x else 0) = (if μ = ν then D.dScalar ν φ x else 0) := by
    intro μ
    by_cases hμν : μ = ν
    · subst hμν; rfl
    · simp [hμν]
  rw [finSum_congr hsingle, finSum_single]

/-- **Bianchi Conservation ⟹ Constant Cosmological Constant**:
    If `G_{αβ} + φ η_{αβ} = κ T_{αβ}` with `div(G) = 0` (contracted Bianchi identity)
    and `div(T) = 0` (stress-energy conservation), then `∇_ν φ = 0` everywhere for all `ν ∈ Fin 4`. -/
theorem bianchi_implies_const_lambda (D : CovariantDeriv F P)
    (G T : Fin 4 → Fin 4 → P → F) (φ : P → F) (κ : F)
    (hEFE : ∀ α β p, G α β p + φ p * minkowskiEta α β = κ * T α β p)
    (hBianchi : ∀ ν x, tensorDiv D G ν x = 0)
    (hCons : ∀ ν x, tensorDiv D T ν x = 0) :
    ∀ ν x, D.dScalar ν φ x = 0 := by
  intro ν x
  have hfun : (fun α β p => G α β p + φ p * minkowskiEta α β) =
              (fun α β p => κ * T α β p) := by
    funext α β p; exact hEFE α β p
  have hdiv : tensorDiv D (fun α β p => G α β p + φ p * minkowskiEta α β) ν x =
              tensorDiv D (fun α β p => κ * T α β p) ν x := by
    rw [hfun]
  rw [tensorDiv_add, tensorDiv_smul, tensorDiv_scalar_metric,
      hBianchi ν x, hCons ν x, zero_add, mul_zero] at hdiv
  exact hdiv

/-- Non-vacuity witness for `CovariantDeriv`: trivial constant-field derivative on `Unit`. -/
def trivialCovariantDeriv (F : Type u) [OrderedField F] : CovariantDeriv F Unit where
  dScalar _ _ _ := 0
  dTensor _ _ _ _ _ := 0
  dTensor_add _ _ _ _ _ _ := (add_zero 0).symm
  dTensor_smul _ c _ _ _ _ := (mul_zero c).symm
  dTensor_metric_compat _ _ α β _ := (zero_mul (minkowskiEta α β)).symm

end BianchiConservation

/-! ## 3. Discrete Graph Conservation / Gauss-Bonnet Flux Cancellation -/

section DiscreteConservation

variable {F : Type u} [OrderedField F]

/-- Discrete divergence / Gauss-Bonnet flux cancellation:
    For any finite graph on `Fin n` with antisymmetric edge flux `J(i, j) = -J(j, i)`,
    the total divergence vanishes identically: `∑_i ∑_j J(i, j) = 0`. -/
theorem discrete_divergence_sum_zero {n : Nat} (J : Fin n → Fin n → F)
    (hAnti : ∀ i j, J i j = -J j i) :
    finSum (fun i => finSum (fun j => J i j)) = 0 := by
  let S := finSum (fun i => finSum (fun j => J i j))
  have hneg : S = -S := by
    calc S
        = finSum (fun i => finSum (fun j => -J j i)) :=
          finSum_congr (fun i => finSum_congr (fun j => hAnti i j))
      _ = finSum (fun i => -finSum (fun j => J j i)) :=
          finSum_congr (fun i => finSum_neg (fun j => J j i))
      _ = -finSum (fun i => finSum (fun j => J j i)) := finSum_neg _
      _ = -finSum (fun j => finSum (fun i => J j i)) := by rw [finSum_swap]
      _ = -S := rfl
  have h2 : S + S = 0 := by
    have h := congrArg (S + ·) hneg
    rw [add_right_neg] at h
    exact h
  exact field_eq_zero_of_add_self h2

end DiscreteConservation

end QuantumGR
