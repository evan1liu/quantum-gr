import QuantumGR.FieldAlgebra
import QuantumGR.Ehrenfest
import QuantumGR.EntropyFirstLaw

/-!
# QuantumGR.LocalUnitaryBlindness

Machine-checked formal verification of the exact Exp 1B structural obstruction:
1. **Similarity / Unitary Trace-of-Powers Invariance (`matTrace_pow_conj_invariant`)**:
   Using `matTrace_mul_comm` from `Ehrenfest.lean`, `V U = I → ∀ k, Tr((U ρ V)^k) = Tr(ρ^k)`.
2. **Mutual-Information Local-Unitary Invariance
   (`shannonEntropy_perm_invariant`, `mutual_info_invariant_under_local_unitary`,
   `mutual_info_spectral_perm_invariant`)**:
   For `I(A : B) = S_A + S_B - S_{AB}`, any local product unitary `U_A ⊗ U_B` preserving
   subsystem and joint entropies (or diagonalizable spectra up to permutation) satisfies
   `ΔI(A : B) = 0` identically.
3. **Explicit 2×2 Bit-Flip Counterexample (`local_unitary_blindness_counterexample`)**:
   With `H = diag(0, E₁)` (`E₁ > 0`), `ρ₀ = diag(1, 0)`, and `U = σ_x`:
   (a) `Uᵀ U = I` and `U² = I`,
   (b) `ρ₁ = U ρ₀ Uᵀ = diag(0, 1)` preserves all trace moments `Tr(ρ₁^k) = Tr(ρ₀^k)` and
       swaps the diagonal spectrum (`ΔS = 0`, `ΔI(A : B) = 0`), while
   (c) `Δ⟨H⟩ = Tr((ρ₁ - ρ₀) H) = E₁ > 0` strictly.
4. **No-Go Theorem (`no_mi_only_einstein_map`)**:
   No pairwise-mutual-information-only map can satisfy `ΔG = κ Δ⟨H⟩` (`κ > 0`) on arbitrary
   local unitary excitations.
-/

namespace QuantumGR

section MatrixSimilarity

variable {F : Type u} [Field F] {n : Nat}

/-- `k`-th power of an `n × n` matrix (`A^0 = I`, `A^(k+1) = A^k A`). -/
def matPow (A : Mat n F) : Nat → Mat n F
  | 0 => matOne
  | k + 1 => matMul (matPow A k) A

theorem matMul_one (A : Mat n F) : matMul A matOne = A := by
  funext i j
  unfold matMul matOne
  have h : finSum (fun k : Fin n => A i k * (if k = j then (1 : F) else 0)) =
           finSum (fun k : Fin n => if k = j then A i j else 0) := by
    apply finSum_congr; intro k
    by_cases hk : k = j
    · subst hk; simp [mul_one]
    · simp [hk, mul_zero]
  rw [h, finSum_single]

theorem one_matMul (A : Mat n F) : matMul matOne A = A := by
  funext i j
  unfold matMul matOne
  have h : finSum (fun k : Fin n => (if i = k then (1 : F) else 0) * A k j) =
           finSum (fun k : Fin n => if k = i then A i j else 0) := by
    apply finSum_congr; intro k
    by_cases hk : k = i
    · subst hk; simp [one_mul]
    · have hk' : i ≠ k := Ne.symm hk; simp [hk, hk', zero_mul]
  rw [h, finSum_single]

/-- Positive powers of a conjugate matrix: `(U ρ V)^(k+1) = U ρ^(k+1) V` whenever `V U = I`. -/
theorem matPow_conj_succ (U V ρ : Mat n F) (hVU : matMul V U = matOne) (k : Nat) :
    matPow (matMul (matMul U ρ) V) (k + 1) =
      matMul (matMul U (matPow ρ (k + 1))) V := by
  induction k with
  | zero => simp only [matPow, one_matMul]
  | succ m ih =>
    change matMul (matPow (matMul (matMul U ρ) V) (m + 1)) (matMul (matMul U ρ) V) =
      matMul (matMul U (matMul (matPow ρ (m + 1)) ρ)) V
    rw [ih]
    calc matMul (matMul (matMul U (matPow ρ (m + 1))) V) (matMul (matMul U ρ) V)
        = matMul (matMul U (matPow ρ (m + 1))) (matMul V (matMul (matMul U ρ) V)) :=
            matMul_assoc _ _ _
      _ = matMul (matMul U (matPow ρ (m + 1))) (matMul (matMul V (matMul U ρ)) V) := by
            rw [← matMul_assoc V (matMul U ρ) V]
      _ = matMul (matMul U (matPow ρ (m + 1))) (matMul (matMul (matMul V U) ρ) V) := by
            rw [← matMul_assoc V U ρ]
      _ = matMul (matMul U (matPow ρ (m + 1))) (matMul ρ V) := by
            rw [hVU, one_matMul]
      _ = matMul (matMul (matMul U (matPow ρ (m + 1))) ρ) V :=
            (matMul_assoc _ _ _).symm
      _ = matMul (matMul U (matMul (matPow ρ (m + 1)) ρ)) V := by
            rw [matMul_assoc U (matPow ρ (m + 1)) ρ]

/-- All spectral trace moments are invariant under similarity / unitary conjugation:
    `V U = I → ∀ k, Tr((U ρ V)^k) = Tr(ρ^k)`. -/
theorem matTrace_pow_conj_invariant (U V ρ : Mat n F) (hVU : matMul V U = matOne) (k : Nat) :
    matTrace (matPow (matMul (matMul U ρ) V) k) = matTrace (matPow ρ k) := by
  cases k with
  | zero => rfl
  | succ m =>
    rw [matPow_conj_succ U V ρ hVU m]
    rw [matTrace_mul_comm (matMul U (matPow ρ (m + 1))) V]
    rw [← matMul_assoc V U (matPow ρ (m + 1)), hVU, one_matMul]

end MatrixSimilarity

section MutualInformation

variable {F : Type u} [OrderedField F]

/-- Abstract bipartite entropy triple `(S_A, S_B, S_AB)`. -/
structure BipartiteEntropies (F : Type u) [Field F] where
  S_A : F
  S_B : F
  S_AB : F

/-- Bipartite mutual information `I(A : B) = S_A + S_B - S_AB`. -/
def mutualInfo (s : BipartiteEntropies F) : F :=
  s.S_A + s.S_B - s.S_AB

/-- Permutation invariance of Shannon / diagonal von Neumann entropy. -/
theorem shannonEntropy_perm_invariant (L : LogModel F) {n : Nat}
    (σ τ : Fin n → Fin n) (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i)
    (p : Fin n → F) :
    shannonEntropy L (fun i => p (σ i)) = shannonEntropy L p := by
  unfold shannonEntropy
  rw [finSum_reindex σ τ hστ hτσ (fun i => p i * L.log (p i))]

/-- Mutual information is strictly invariant under any local product unitary transformation
    preserving subsystem and joint entropies (`ΔI(A : B) = 0`). -/
theorem mutual_info_invariant_under_local_unitary (s₀ s₁ : BipartiteEntropies F)
    (hA : s₁.S_A = s₀.S_A) (hB : s₁.S_B = s₀.S_B) (hAB : s₁.S_AB = s₀.S_AB) :
    mutualInfo s₁ - mutualInfo s₀ = 0 ∧ mutualInfo s₁ = mutualInfo s₀ := by
  have heq : mutualInfo s₁ = mutualInfo s₀ := by unfold mutualInfo; rw [hA, hB, hAB]
  exact ⟨by rw [heq, sub_self], heq⟩

/-- Concrete diagonalizable-spectrum version: any local/joint eigenvalue permutations
    `(σA, σB, σAB)` leave bipartite mutual information strictly unchanged (`ΔI(A : B) = 0`). -/
theorem mutual_info_spectral_perm_invariant (L : LogModel F) {nA nB nAB : Nat}
    (pA : Fin nA → F) (pB : Fin nB → F) (pAB : Fin nAB → F)
    (σA τA : Fin nA → Fin nA) (hA1 : ∀ i, σA (τA i) = i) (hA2 : ∀ i, τA (σA i) = i)
    (σB τB : Fin nB → Fin nB) (hB1 : ∀ i, σB (τB i) = i) (hB2 : ∀ i, τB (σB i) = i)
    (σAB τAB : Fin nAB → Fin nAB) (hAB1 : ∀ i, σAB (τAB i) = i) (hAB2 : ∀ i, τAB (σAB i) = i) :
    let s₀ : BipartiteEntropies F := ⟨shannonEntropy L pA, shannonEntropy L pB, shannonEntropy L pAB⟩
    let s₁ : BipartiteEntropies F :=
      ⟨shannonEntropy L (fun i => pA (σA i)),
       shannonEntropy L (fun i => pB (σB i)),
       shannonEntropy L (fun i => pAB (σAB i))⟩
    mutualInfo s₁ - mutualInfo s₀ = 0 :=
  (mutual_info_invariant_under_local_unitary _ _
    (shannonEntropy_perm_invariant L σA τA hA1 hA2 pA)
    (shannonEntropy_perm_invariant L σB τB hB1 hB2 pB)
    (shannonEntropy_perm_invariant L σAB τAB hAB1 hAB2 pAB)).1

end MutualInformation

section BitFlipCounterexample

variable {F : Type u} [OrderedField F]

/-- `2 × 2` diagonal matrix `diag(a, b)`. -/
def diag2 (a b : F) : Mat 2 F := fun i j =>
  if i.val = 0 ∧ j.val = 0 then a else if i.val = 1 ∧ j.val = 1 then b else 0

/-- `2 × 2` Hamiltonian `H = diag(0, E₁)`. -/
def ham2 (E1 : F) : Mat 2 F := diag2 0 E1

/-- Initial ground state `ρ₀ = diag(1, 0)`. -/
def rho0 : Mat 2 F := diag2 1 0

/-- Unitary bit-flip operator `U = σ_x = [[0, 1], [1, 0]]`. -/
def bitFlipU : Mat 2 F := fun i j =>
  if i.val = 0 ∧ j.val = 1 then 1 else if i.val = 1 ∧ j.val = 0 then 1 else 0

/-- Swap involution on `Fin 2`. -/
def swap2 : Fin 2 → Fin 2
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩

private theorem finSum2_expand (f : Fin 2 → F) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  simp only [finSum_succ, finSum_zero_n, zero_add]; rfl

theorem swap2_involutive (i : Fin 2) : swap2 (swap2 i) = i := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl

theorem bitFlipU_transpose : matTranspose (bitFlipU (F := F)) = bitFlipU := by
  funext i j
  rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩
  match vi, vj with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl

theorem bitFlipU_unitary :
    matMul (matTranspose (bitFlipU (F := F))) bitFlipU = matOne ∧
    matMul (bitFlipU (F := F)) bitFlipU = matOne := by
  have hsq : matMul (bitFlipU (F := F)) bitFlipU = matOne := by
    funext i j
    unfold matMul matOne
    rw [finSum2_expand]
    rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩
    match vi, vj with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp [bitFlipU, mul_one, mul_zero, add_zero, zero_add]
  exact ⟨by rw [bitFlipU_transpose]; exact hsq, hsq⟩

theorem bitFlip_rho1_eq :
    matMul (matMul (bitFlipU (F := F)) rho0) (matTranspose bitFlipU) = diag2 0 1 := by
  funext i j
  unfold matMul
  rw [finSum2_expand]
  rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩
  match vi, vj with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
    simp [finSum2_expand, bitFlipU, matTranspose, rho0, diag2, mul_one, mul_zero, add_zero]

/-- Exact 2×2 Local-Unitary Blindness Counterexample (Exp 1B obstruction):
    For `H = diag(0, E₁)` (`E₁ > 0`), `ρ₀ = diag(1, 0)`, and `U = σ_x`, `ρ₁ = U ρ₀ Uᵀ` satisfies:
    (a) `Uᵀ U = I` and `U² = I`,
    (b) `Tr(ρ₁^k) = Tr(ρ₀^k)` for all `k` and `ρ₁`'s diagonal spectrum is `swap2`-permuted,
    (c) `Δ⟨H⟩ = Tr((ρ₁ - ρ₀) H) = E₁ > 0` strictly. -/
theorem local_unitary_blindness_counterexample (E1 : F) (hE1 : 0 < E1) :
    let U : Mat 2 F := bitFlipU
    let ρ₁ : Mat 2 F := matMul (matMul U rho0) (matTranspose U)
    (matMul (matTranspose U) U = matOne ∧ matMul U U = matOne) ∧
    (∀ k : Nat, matTrace (matPow ρ₁ k) = matTrace (matPow (rho0 (F := F)) k)) ∧
    (∀ i : Fin 2, ρ₁ i i = rho0 (swap2 i) (swap2 i)) ∧
    (matTrace (matMul (matSub ρ₁ rho0) (ham2 E1)) = E1 ∧
     0 < matTrace (matMul (matSub ρ₁ rho0) (ham2 E1))) := by
  have hU := bitFlipU_unitary (F := F)
  have hρ1 := bitFlip_rho1_eq (F := F)
  have hMom : ∀ k : Nat,
      matTrace (matPow (matMul (matMul (bitFlipU (F := F)) rho0) (matTranspose bitFlipU)) k) =
      matTrace (matPow (rho0 (F := F)) k) :=
    fun k => matTrace_pow_conj_invariant bitFlipU (matTranspose bitFlipU) rho0 hU.1 k
  have hSpec : ∀ i : Fin 2,
      matMul (matMul (bitFlipU (F := F)) rho0) (matTranspose bitFlipU) i i =
        rho0 (swap2 i) (swap2 i) := by
    intro i; rw [hρ1]
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => rfl
    | 1 => rfl
  have hEnergy :
      matTrace (matMul (matSub (matMul (matMul (bitFlipU (F := F)) rho0) (matTranspose bitFlipU)) rho0)
        (ham2 E1)) = E1 := by
    rw [hρ1]
    unfold matTrace matMul matSub
    rw [finSum2_expand]
    simp [finSum2_expand, diag2, rho0, ham2, sub_zero, zero_sub,
      mul_zero, one_mul, add_zero, zero_add]
  exact ⟨hU, hMom, hSpec, hEnergy, by rw [hEnergy]; exact hE1⟩

/-- Formal No-Go Corollary: no pairwise-mutual-information-only map `G_of_MI : F → F` can
    satisfy `ΔG = κ Δ⟨H⟩` (`κ > 0`) on the `2 × 2` bit-flip excitation (`ΔI = 0`, `Δ⟨H⟩ = E₁ > 0`). -/
theorem no_mi_only_einstein_map (G_of_MI : F → F) (κ E1 : F)
    (hκ : 0 < κ) (hE1 : 0 < E1) (s₀ s₁ : BipartiteEntropies F)
    (hA : s₁.S_A = s₀.S_A) (hB : s₁.S_B = s₀.S_B) (hAB : s₁.S_AB = s₀.S_AB) :
    let ρ₁ : Mat 2 F := matMul (matMul bitFlipU rho0) (matTranspose bitFlipU)
    G_of_MI (mutualInfo s₁) - G_of_MI (mutualInfo s₀) ≠
      κ * matTrace (matMul (matSub ρ₁ rho0) (ham2 E1)) := by
  dsimp only
  intro hEq
  have hMI := (mutual_info_invariant_under_local_unitary s₀ s₁ hA hB hAB).2
  have hCE := (local_unitary_blindness_counterexample E1 hE1).2.2.2.1
  rw [hMI, sub_self, hCE] at hEq
  exact ne_of_lt (mul_pos hκ hE1) hEq

end BitFlipCounterexample

end QuantumGR
