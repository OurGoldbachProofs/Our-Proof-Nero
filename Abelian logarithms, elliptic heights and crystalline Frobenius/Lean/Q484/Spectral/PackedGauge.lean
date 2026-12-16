import Q484.Spectral.PackedChain
import Q484.Spectral.GaugeRank

namespace Q484.Spectral

open Matrix

variable {K I H α β : Type*} [Field K] {A r s B : ℕ}

def repeatIndex (u : (Fin r × Fin B) × (I × H)) : (Fin r × I) × (Fin B × H) :=
  ((u.1.1, u.2.1), (u.1.2, u.2.2))

def repeatEquiv (r B : ℕ) (I H : Type*) :
    ((Fin r × Fin B) × (I × H)) ≃ ((Fin r × I) × (Fin B × H)) where
  toFun := repeatIndex
  invFun u := ((u.1.1, u.2.1), (u.1.2, u.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableEq I] [DecidableEq H]

def repeatedInput (I : Type*) [DecidableEq I] (c : Fin A → Matrix H H K)
    (i : Fin A) : Matrix (I × H) (I × H) K :=
  Matrix.kronecker (1 : Matrix I I K) (c i)

noncomputable def compressedGauge (r s j : ℕ) (x : K) (c : Fin A → Matrix H H K) :
    Matrix (Fin (packingBound A r s) × H) (Fin (packingBound A r s) × H) K :=
  Matrix.of fun u v => x ^ (((u.1.val : ℤ) - v.1.val)^2 : ℤ) *
    assignedTransition r s j (fun i => c i u.2 v.2) u.1 v.1

noncomputable def packedMain (I : Type*) [DecidableEq I] (r s j : ℕ)
    (x : K) (c : Fin A → Matrix H H K) :=
  (Matrix.kronecker (1 : Matrix (Fin r × I) (Fin r × I) K)
    (compressedGauge r s j x c)).submatrix repeatIndex repeatIndex

noncomputable def packedWeight (r B : ℕ) (I H : Type*) (x : K) (j : ℕ)
    (u : (Fin r × Fin B) × (I × H)) := gaugeWeight x j u.1

variable [Fintype I] [Fintype H]

theorem packedGauge_step (I : Type*) [DecidableEq I] [Fintype I]
    (r s j : ℕ) (x : K) (hx : x ≠ 0) (c : Fin A → Matrix H H K) :
    (blockGauge r s j (repeatedInput I c)).map (Polynomial.eval x) =
    diagonal (packedWeight r (packingBound A r s) I H x (j+1)) *
      packedMain I r s j x c *
      diagonal (fun u => (packedWeight r (packingBound A r s) I H x j u)⁻¹) := by
  ext u v
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change ((gaugeMatrix r (assignedTransition r s j
    (fun i => repeatedInput I c i u.2 v.2))).map (Polynomial.eval x)) u.1 v.1 = _
  rw [gaugeMatrix_conjugation r _ x hx ((j : ℤ)+1), Matrix.mul_diagonal,
    Matrix.diagonal_mul, add_sub_cancel_right]
  by_cases ha : u.1.1 = v.1.1 <;> by_cases hi : u.2.1 = v.2.1 <;>
    simp [packedWeight, packedMain, Matrix.kronecker, Matrix.kroneckerMap,
      repeatIndex, Matrix.one_apply, Prod.ext_iff, ha, hi, compressedGauge,
      repeatedInput, assignedTransition]

theorem packedGauge_chain (hr : 0 < r) (x : K) (hx : x ≠ 0)
    (c : ℕ → Fin A → Matrix H H K)
    (C : ℕ → Matrix (Fin A × (I × H)) (Fin A × (I × H)) K)
    (L : Matrix α ((Fin r × Fin (packingBound A r s)) × (I × H)) K)
    (R : Matrix ((Fin r × Fin (packingBound A r s)) × (I × H)) β K) :
    let e := chainPacking (I × H) A r s hr
    let D := fun j => diagonal (packedWeight r (packingBound A r s) I H x j)
    let E := fun j => diagonal (fun u => (packedWeight r (packingBound A r s) I H x j u)⁻¹)
    let P := fun j => padMatrix (e (j+1)) (e j) (C j)
    (L * gaugeProduct (fun j =>
      (blockGauge r s j (repeatedInput I (c j))).map (Polynomial.eval x) + P j) s * R =
      (L * D s) * gaugeProduct (fun j =>
        packedMain I r s j x (c j) + E (j+1) * P j * D j) s * (E 0 * R)) ∧
    ∀ j, (E (j+1) * P j * D j).rank = (C j).rank := by
  intro e D E P
  have hDE : ∀ j, D j * E j = 1 := by
    intro j
    ext u v
    unfold D E
    rw [Matrix.diagonal_mul]
    by_cases h : u = v
    · subst v
      simp [packedWeight, gaugeWeight, zpow_ne_zero _ hx]
    · simp [h]
  have hED : ∀ j, E j * D j = 1 := by
    intro j
    ext u v
    unfold D E
    rw [Matrix.diagonal_mul]
    by_cases h : u = v
    · subst v
      simp [packedWeight, gaugeWeight, zpow_ne_zero _ hx]
    · simp [h]
  constructor
  · let M := fun j => packedMain I r s j x (c j) + E (j+1) * P j * D j
    have step : (fun j => (blockGauge r s j (repeatedInput I (c j))).map
        (Polynomial.eval x) + P j) = (fun j => D (j+1) * M j * E j) := by
      funext j
      dsimp only [M]
      rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc (D (j+1)) _ (D j),
        ← Matrix.mul_assoc (D (j+1)) (E (j+1)), hDE, Matrix.one_mul,
        Matrix.mul_assoc (P j), hDE, Matrix.mul_one, packedGauge_step I r s j x hx]
    rw [step, gaugeProduct_endpoints M D E hDE hED]
  · intro j
    exact (gaugeRank_eq (P j) _ (D (j+1)) _ (E j) (hDE _) (hDE _)).trans
      (rank_padMatrix _ _ _)

end Q484.Spectral
