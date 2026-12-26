import QuantumGR.FieldAlgebra

/-!
# QuantumGR.DiscreteReggeGaussBonnet

Machine-checked formal verification of:
1. **Discrete 2D Gauss-Bonnet Theorem (`discrete_gauss_bonnet_triangulation`)**:
   For any closed triangulated 2-manifold (`3 * T = 2 * E`) with Euclidean triangle angle
   sum `T · π`, `∑_v δ_v = (2 V - T) π = 2 π (V - E + T) = 2 π χ`.
2. **2-Torus Specialization (`torus_regge_deficit_sum_zero`, `torus_grid_regge_deficit_sum_zero`)**:
   On any 2-torus (`χ = 0 ↔ 2 V = T`), including the Exp 1B `L × L` periodic torus grid
   (`V = L²`, `E = 3 L²`, `T = 2 L²`), `∑_v δ_v = 0` identically.
3. **Universal `d`-Dimensional Jacobson Prefactor Cancellation
   (`jacobson_ddim_prefactor_cancellation`)**:
   For every `d ≥ 2`, the RNC area-deficit coefficient `-1 / (2 d (d + 2))` and CHM modular
   radial coefficient `1 / (d (d + 2))` cancel `1 / (d (d + 2))`, giving `G₀₀ = 8π G_eff T₀₀`
   with `G_eff = 1 / (4 η)` universally for all `d ≥ 2`.
-/

namespace QuantumGR

section NatCastAndConstSum

variable {F : Type u} [Field F]

theorem ofNat_add (m n : Nat) :
    (Field.ofNat (m + n) : F) = Field.ofNat m + Field.ofNat n := by
  induction n with
  | zero => symm; exact add_zero _
  | succ k ih => rw [Nat.add_succ, ofNat_add_one, ih, ofNat_add_one, add_assoc]

theorem ofNat_mul (m n : Nat) :
    (Field.ofNat (m * n) : F) = Field.ofNat m * Field.ofNat n := by
  induction n with
  | zero => rw [Nat.mul_zero]; symm; exact mul_zero _
  | succ k ih => rw [Nat.mul_succ, ofNat_add, ih, ofNat_add_one, left_distrib, mul_one]

theorem finSum_const {n : Nat} (c : F) :
    finSum (fun _ : Fin n => c) = Field.ofNat n * c := by
  induction n with
  | zero => rw [finSum_zero_n]; symm; exact zero_mul c
  | succ k ih => rw [finSum_succ, ih, ofNat_add_one, right_distrib, one_mul]

end NatCastAndConstSum

section DiscreteGaussBonnet

variable {F : Type u} [OrderedField F]

/-- Sum of triangle interior angles incident at vertex `v`. -/
def vertexAngleSum {V T : Nat} (corner : Fin T → Fin 3 → Fin V)
    (angle : Fin T → Fin 3 → F) (v : Fin V) : F :=
  finSum (fun t : Fin T =>
    finSum (fun c : Fin 3 => if corner t c = v then angle t c else 0))

/-- Regge vertex deficit angle `δ_v = 2π - ∑_{t ∋ v} θ_v(t)`. -/
def reggeDeficit (pi : F) {V T : Nat} (corner : Fin T → Fin 3 → Fin V)
    (angle : Fin T → Fin 3 → F) (v : Fin V) : F :=
  (2 : F) * pi - vertexAngleSum corner angle v

/-- Euler characteristic `χ = V - E + T` in `F`. -/
def eulerChar (V E T : Nat) : F :=
  Field.ofNat V - Field.ofNat E + Field.ofNat T

private theorem finSum3_expand (f : Fin 3 → F) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  simp only [finSum_succ, finSum_zero_n, zero_add]; rfl

/-- Double-counting incidence: `∑_v ∑_{t ∋ v} θ_v(t) = ∑_t (θ₁(t) + θ₂(t) + θ₃(t))`. -/
theorem sum_vertexAngleSum_eq_sum_triangleAngles {V T : Nat}
    (corner : Fin T → Fin 3 → Fin V) (angle : Fin T → Fin 3 → F) :
    finSum (fun v : Fin V => vertexAngleSum corner angle v) =
      finSum (fun t : Fin T =>
        angle t ⟨0, by omega⟩ + angle t ⟨1, by omega⟩ + angle t ⟨2, by omega⟩) := by
  unfold vertexAngleSum
  rw [finSum_swap]
  apply finSum_congr; intro t
  rw [finSum_swap, ← finSum3_expand]
  apply finSum_congr; intro c
  have hswap : finSum (fun v : Fin V => if corner t c = v then angle t c else 0) =
               finSum (fun v : Fin V => if v = corner t c then angle t c else 0) := by
    apply finSum_congr; intro v
    by_cases h : v = corner t c
    · subst h; simp
    · have h' : corner t c ≠ v := Ne.symm h; simp [h, h']
  rw [hswap, finSum_single]

/-- Discrete 2D Gauss-Bonnet Theorem on any closed triangulated 2-manifold (`3 * T = 2 * E`):
    `∑_v δ_v = (2 V - T) π = 2 π (V - E + T) = 2 π χ`. -/
theorem discrete_gauss_bonnet_triangulation (pi : F) {V E T : Nat}
    (corner : Fin T → Fin 3 → Fin V) (angle : Fin T → Fin 3 → F)
    (hClosed : 3 * T = 2 * E)
    (hAngles : finSum (fun t : Fin T =>
        angle t ⟨0, by omega⟩ + angle t ⟨1, by omega⟩ + angle t ⟨2, by omega⟩) =
      Field.ofNat T * pi) :
    finSum (fun v : Fin V => reggeDeficit pi corner angle v) =
      ((2 : F) * Field.ofNat V - Field.ofNat T) * pi ∧
    finSum (fun v : Fin V => reggeDeficit pi corner angle v) =
      (2 : F) * pi * eulerChar (F := F) V E T := by
  have h1 : finSum (fun v : Fin V => reggeDeficit pi corner angle v) =
      ((2 : F) * Field.ofNat V - Field.ofNat T) * pi := by
    unfold reggeDeficit
    rw [finSum_sub, finSum_const, sum_vertexAngleSum_eq_sum_triangleAngles, hAngles]
    rw [sub_mul, ← mul_assoc, mul_comm (Field.ofNat V) (2 : F)]
  have hCast : (3 : F) * Field.ofNat T = (2 : F) * Field.ofNat E := by
    have hEq : (Field.ofNat (3 * T) : F) = Field.ofNat (2 * E) := congrArg Field.ofNat hClosed
    rw [ofNat_mul, ofNat_mul] at hEq; exact hEq
  have hChi : (2 : F) * eulerChar (F := F) V E T =
      (2 : F) * Field.ofNat V - Field.ofNat T := by
    unfold eulerChar
    have h3 : (3 : F) = (2 : F) + 1 := rfl
    rw [left_distrib, mul_sub, ← hCast, h3, right_distrib, one_mul]
    let A : F := (2 : F) * Field.ofNat V
    let B : F := (2 : F) * Field.ofNat T
    let C : F := Field.ofNat T
    change A - (B + C) + B = A - C
    rw [sub_eq_add_neg, neg_add, add_assoc, add_assoc, add_comm (-C) B,
        ← add_assoc (-B) B (-C), add_left_neg, zero_add, ← sub_eq_add_neg]
  refine ⟨h1, ?_⟩
  rw [h1, ← hChi, mul_assoc, mul_comm (eulerChar (F := F) V E T) pi, ← mul_assoc]

/-- Pointwise Euclidean triangle angle sum implies total angle sum `T * π`. -/
theorem triangle_angle_sum_of_pointwise (pi : F) {T : Nat}
    (angle : Fin T → Fin 3 → F)
    (hTri : ∀ t : Fin T,
      angle t ⟨0, by omega⟩ + angle t ⟨1, by omega⟩ + angle t ⟨2, by omega⟩ = pi) :
    finSum (fun t : Fin T =>
      angle t ⟨0, by omega⟩ + angle t ⟨1, by omega⟩ + angle t ⟨2, by omega⟩) =
      Field.ofNat T * pi := by
  rw [finSum_congr hTri, finSum_const]

/-- 2-Torus Regge deficit sum vanishes identically (`χ = 0 ↔ 2 V = T ⟹ ∑_v δ_v = 0`). -/
theorem torus_regge_deficit_sum_zero (pi : F) {V E T : Nat}
    (corner : Fin T → Fin 3 → Fin V) (angle : Fin T → Fin 3 → F)
    (hClosed : 3 * T = 2 * E) (hTorus : 2 * V = T)
    (hAngles : finSum (fun t : Fin T =>
        angle t ⟨0, by omega⟩ + angle t ⟨1, by omega⟩ + angle t ⟨2, by omega⟩) =
      Field.ofNat T * pi) :
    finSum (fun v : Fin V => reggeDeficit pi corner angle v) = 0 := by
  have hGB := (discrete_gauss_bonnet_triangulation pi corner angle hClosed hAngles).1
  have h2V : (2 : F) * Field.ofNat V = Field.ofNat T := by
    have hEq : (Field.ofNat (2 * V) : F) = Field.ofNat T := congrArg Field.ofNat hTorus
    rw [ofNat_mul] at hEq; exact hEq
  rw [hGB, h2V, sub_self, zero_mul]

/-- Exp 1B `L × L` periodic torus triangulation (`V = L²`, `E = 3 L²`, `T = 2 L²`):
    automatically satisfies `χ = 0` and `∑_v δ_v = 0`. -/
theorem torus_grid_regge_deficit_sum_zero (pi : F) (L : Nat)
    (corner : Fin (2 * (L * L)) → Fin 3 → Fin (L * L))
    (angle : Fin (2 * (L * L)) → Fin 3 → F)
    (hTri : ∀ t : Fin (2 * (L * L)),
      angle t ⟨0, by omega⟩ + angle t ⟨1, by omega⟩ + angle t ⟨2, by omega⟩ = pi) :
    eulerChar (F := F) (L * L) (3 * (L * L)) (2 * (L * L)) = 0 ∧
    finSum (fun v : Fin (L * L) => reggeDeficit pi corner angle v) = 0 := by
  have hClosed : 3 * (2 * (L * L)) = 2 * (3 * (L * L)) := by omega
  have hAngles := triangle_angle_sum_of_pointwise pi angle hTri
  have hZero := torus_regge_deficit_sum_zero pi corner angle hClosed rfl hAngles
  have hChi : eulerChar (F := F) (L * L) (3 * (L * L)) (2 * (L * L)) = 0 := by
    unfold eulerChar
    rw [ofNat_mul 3 (L * L), ofNat_mul 2 (L * L)]
    have h3 : (Field.ofNat 3 : F) = 1 + Field.ofNat 2 := by rw [add_comm]; rfl
    rw [h3, right_distrib, one_mul]
    let x : F := Field.ofNat (L * L)
    let y : F := Field.ofNat 2 * x
    change x - (x + y) + y = 0
    rw [sub_eq_add_neg, neg_add, ← add_assoc, add_right_neg, zero_add, add_left_neg]
  exact ⟨hChi, hZero⟩

end DiscreteGaussBonnet

section JacobsonDDim

variable {F : Type u} [OrderedField F]

/-- Fixed-volume RNC area-deficit coefficient:
    `(x - 1) / (6 x (x + 2)) - 1 / (6 x) = -1 / (2 x (x + 2))`. -/
theorem rnc_area_deficit_coeff {x : F} (hx : x ≠ 0) (hx2 : x + 2 ≠ 0) :
    (x - 1) / ((6 : F) * x * (x + 2)) - 1 / ((6 : F) * x) =
      -(1 / ((2 : F) * x * (x + 2))) := by
  have h2 : (2 : F) ≠ 0 := ofNat_ne_zero (n := 2) (by decide)
  have h6 : (6 : F) ≠ 0 := ofNat_ne_zero (n := 6) (by decide)
  have h6eq : (6 : F) = (3 : F) * (2 : F) := ofNat_mul 3 2
  have hden6x : (6 : F) * x ≠ 0 := mul_ne_zero h6 hx
  have hden6 : (6 : F) * x * (x + 2) ≠ 0 := mul_ne_zero hden6x hx2
  have hden2 : (2 : F) * x * (x + 2) ≠ 0 := mul_ne_zero (mul_ne_zero h2 hx) hx2
  apply mul_right_cancel hden6
  rw [sub_mul, div_mul_cancel _ hden6]
  have hterm2 : (1 / ((6 : F) * x)) * ((6 : F) * x * (x + 2)) = x + 2 := by
    rw [← mul_assoc, div_mul_cancel 1 hden6x, one_mul]
  have hrhs : -(1 / ((2 : F) * x * (x + 2))) * ((6 : F) * x * (x + 2)) = -(3 : F) := by
    rw [neg_mul]; congr 1
    have hfac : (6 : F) * x * (x + 2) = (3 : F) * ((2 : F) * x * (x + 2)) := by
      rw [h6eq, mul_assoc (3 : F) 2 x, mul_assoc (3 : F) (2 * x) (x + 2)]
    rw [hfac, mul_comm (3 : F), ← mul_assoc, div_mul_cancel 1 hden2, one_mul]
  rw [hterm2, hrhs]
  have h3eq : (3 : F) = 1 + 2 := by rw [add_comm]; rfl
  rw [h3eq, neg_add, sub_eq_add_neg, sub_eq_add_neg, neg_add,
      add_assoc, ← add_assoc (-1) (-x) (-2), add_comm (-1) (-x),
      ← add_assoc x (-x + -1) (-2), ← add_assoc x (-x) (-1), add_right_neg, zero_add]

/-- Casini-Huerta-Myers modular Hamiltonian radial-integral coefficient:
    `(1 / 2) * (1 / x - 1 / (x + 2)) = 1 / (x * (x + 2))`. -/
theorem chm_modular_radial_coeff {x : F} (hx : x ≠ 0) (hx2 : x + 2 ≠ 0) :
    (1 / (2 : F)) * (1 / x - 1 / (x + 2)) = 1 / (x * (x + 2)) := by
  have h2 : (2 : F) ≠ 0 := ofNat_ne_zero (n := 2) (by decide)
  have hden : x * (x + 2) ≠ 0 := mul_ne_zero hx hx2
  apply mul_right_cancel hden
  rw [div_mul_cancel 1 hden, mul_assoc, sub_mul]
  have t1 : (1 / x) * (x * (x + 2)) = x + 2 := by
    rw [← mul_assoc, div_mul_cancel 1 hx, one_mul]
  have t2 : (1 / (x + 2)) * (x * (x + 2)) = x := by
    rw [mul_comm x (x + 2), ← mul_assoc, div_mul_cancel 1 hx2, one_mul]
  rw [t1, t2, add_comm x 2, add_sub_cancel, div_mul_cancel 1 h2]

/-- Universal `d`-dimensional Jacobson equilibrium theorem (`THEORY.md` Section 3.1):
    For EVERY spatial dimension `d ≥ 2`, `η · c_area(d) · R^(d) + 2π · c_mod(d) · T₀₀ = 0`
    with `G₀₀ = (1/2) R^(d)` and `η ≠ 0` implies `G₀₀ = 8π G_eff T₀₀` with
    `G_eff = 1 / (4 η)` independent of `d`. -/
theorem jacobson_ddim_prefactor_cancellation (d : Nat) (hd : 2 ≤ d)
    (pi η R_d G00 T00 : F) (hη : η ≠ 0)
    (hG00 : G00 = (1 / (2 : F)) * R_d)
    (hEq :
      let df : F := Field.ofNat d
      let cArea : F := (df - 1) / ((6 : F) * df * (df + 2)) - 1 / ((6 : F) * df)
      let cMod : F := (1 / (2 : F)) * (1 / df - 1 / (df + 2))
      η * (cArea * R_d) + (2 : F) * pi * (cMod * T00) = 0) :
    G00 = (8 : F) * pi * (1 / ((4 : F) * η)) * T00 := by
  have hdf : (Field.ofNat d : F) ≠ 0 := ofNat_ne_zero (by omega)
  have hdf2_eq : (Field.ofNat d : F) + 2 = Field.ofNat (d + 2) := (ofNat_add d 2).symm
  have hdf2 : (Field.ofNat d : F) + 2 ≠ 0 := by rw [hdf2_eq]; exact ofNat_ne_zero (by omega)
  have h4 : (4 : F) ≠ 0 := ofNat_ne_zero (n := 4) (by decide)
  have h4η : (4 : F) * η ≠ 0 := mul_ne_zero h4 hη
  have hden : (Field.ofNat d : F) * (Field.ofNat d + 2) ≠ 0 := mul_ne_zero hdf hdf2
  dsimp only at hEq
  rw [rnc_area_deficit_coeff hdf hdf2, chm_modular_radial_coeff hdf hdf2] at hEq
  have hmul : (η * (-(1 / ((2 : F) * Field.ofNat d * (Field.ofNat d + 2))) * R_d) +
      (2 : F) * pi * (1 / (Field.ofNat d * (Field.ofNat d + 2)) * T00)) *
      (Field.ofNat d * (Field.ofNat d + 2)) = 0 := by rw [hEq, zero_mul]
  rw [right_distrib] at hmul
  have hterm1 : (η * (-(1 / ((2 : F) * Field.ofNat d * (Field.ofNat d + 2))) * R_d)) *
      (Field.ofNat d * (Field.ofNat d + 2)) = -(η * G00) := by
    rw [neg_mul, mul_neg, neg_mul]; congr 1
    rw [hG00, mul_assoc η]; congr 1
    have hsplit : 1 / ((2 : F) * Field.ofNat d * (Field.ofNat d + 2)) =
        (1 / (2 : F)) * (1 / (Field.ofNat d * (Field.ofNat d + 2))) := by
      rw [mul_assoc (2 : F), one_div, one_div, one_div, inv_mul]
    rw [hsplit, mul_assoc (1 / (2 : F)), mul_assoc (1 / (2 : F))]
    congr 1
    rw [mul_comm (1 / (Field.ofNat d * (Field.ofNat d + 2))) R_d,
        mul_assoc R_d, div_mul_cancel 1 hden, mul_one]
  have hterm2 : ((2 : F) * pi * (1 / (Field.ofNat d * (Field.ofNat d + 2)) * T00)) *
      (Field.ofNat d * (Field.ofNat d + 2)) = (2 : F) * pi * T00 := by
    rw [mul_assoc ((2 : F) * pi)]; congr 1
    rw [mul_comm (1 / (Field.ofNat d * (Field.ofNat d + 2))) T00,
        mul_assoc T00, div_mul_cancel 1 hden, mul_one]
  rw [hterm1, hterm2] at hmul
  have hηG : η * G00 = (2 : F) * pi * T00 := by
    have hneg := neg_eq_of_add_eq_zero hmul; rw [neg_neg] at hneg; exact hneg
  apply mul_left_cancel hη
  rw [hηG]
  have h8 : (8 : F) = (2 : F) * (4 : F) := ofNat_mul 2 4
  apply mul_right_cancel h4
  have hL : ((2 : F) * pi * T00) * 4 = (8 : F) * pi * T00 := by
    rw [mul_assoc, mul_comm T00 4, ← mul_assoc, mul_assoc (2 : F) pi 4,
        mul_comm pi 4, ← mul_assoc, ← h8]
  have hR : (η * ((8 : F) * pi * (1 / ((4 : F) * η)) * T00)) * 4 = (8 : F) * pi * T00 := by
    calc (η * ((8 : F) * pi * (1 / ((4 : F) * η)) * T00)) * 4
        = ((8 : F) * pi * (1 / ((4 : F) * η)) * T00) * ((4 : F) * η) := by
          rw [mul_comm η, mul_assoc, mul_comm η 4]
      _ = (8 : F) * pi * ((1 / ((4 : F) * η)) * ((4 : F) * η)) * T00 := by
          rw [mul_assoc ((8 : F) * pi * (1 / ((4 : F) * η))), mul_comm T00 ((4 : F) * η),
              ← mul_assoc ((8 : F) * pi * (1 / ((4 : F) * η))),
              mul_assoc ((8 : F) * pi) (1 / ((4 : F) * η)) ((4 : F) * η)]
      _ = (8 : F) * pi * T00 := by rw [div_mul_cancel 1 h4η, mul_one]
  rw [hL, hR]

end JacobsonDDim

end QuantumGR
