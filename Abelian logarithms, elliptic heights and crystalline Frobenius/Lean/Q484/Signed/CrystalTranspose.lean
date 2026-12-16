import Q484.Signed.CrystalScale
import Q484.Signed.DirectionRootFrob

namespace Q484.Signed
open scoped Matrix
variable {ι F L : Type*} [Field F] [Field L] [Algebra F L]

theorem matrixField_transpose (F : Type*) [Field F] [Algebra F L]
    (T : Matrix (Fin 2) (Fin 2) L) : matrixField F Tᵀ = matrixField F T := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j⟩, rfl⟩
    exact matrixField_entry F T j i
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j⟩, rfl⟩
    exact matrixField_entry F Tᵀ j i

theorem matrixField_crystal_transpose (F : Type*) [Field F] [Algebra F L]
    (Φ φ : Matrix (Fin 2) (Fin 2) L) (p : ℕ) (hp : (p : L) ≠ 0)
    (hφ : φ = (p : L)⁻¹ • Φᵀ) : matrixField F Φ = matrixField F φ :=
  (matrixField_transpose F Φ).symm.trans (matrixField_crystal_scale F Φᵀ φ p hp hφ)

/-- The rows of Φ give images of differentials. Acting on coefficient
columns therefore uses the transpose before division by p. -/
theorem fine_crystal_transpose (q : ι → L) (h : Sym2 ι → L)
    (Φ φ : Matrix (Fin 2) (Fin 2) L) (p : ℕ) (hp : (p : L) ≠ 0)
    (hφ : φ = (p : L)⁻¹ • Φᵀ)
    (hi : AlgebraicIndependent (matrixField F Φ) (Sum.elim q h)) :
    AlgebraicIndependent (matrixField F φ) (Sum.elim q h) ∧
    ∃ α β : matrixField F φ, (α : L) = φ 0 0 ∧ (β : L) = φ 1 0 ∧
      (α : L) = Φ 0 0 / (p : L) ∧ (β : L) = Φ 0 1 / (p : L) := by
  exact fine_crystal_scale (F := F) q h Φᵀ φ p hp hφ (by rw [matrixField_transpose]; exact hi)

theorem rootPR_crystal_transpose (Φ φ : Matrix (Fin 2) (Fin 2) L)
    (p : ℕ) (hp : (p : L) ≠ 0) (hφ : φ = (p : L)⁻¹ • Φᵀ)
    (a : L) (roots : Fin 2 → L) (hd : (p : L) + 1 - a ≠ 0)
    (h : ∀ j, roots j ^ 2 - a * roots j + (p : L) = 0)
    (hne : roots 0 ≠ roots 1) (v : Fin 2 → L) (u : Bool) :
    let M : Matrix (Fin 2) (Fin 2) L := !![0, -(1 / (p : L)); 1, a / p]
    let w := (1 - M) ^ 2 *ᵥ v
    rootPR (φ 0 0) (φ 1 0) (fun j => (roots j)⁻¹)
      (fun j => w 0 + (roots j)⁻¹ * w 1) u =
      if u then -(Φ 0 1 / (p : L)) * v 1 else v 0 + Φ 0 0 / (p : L) * v 1 := by
  intro M w
  have he (i : Fin 2) : φ i 0 = Φ 0 i / (p : L) := by
    simp [hφ, div_eq_mul_inv, mul_comm]
  rw [he 0, he 1]
  exact rootPR_frob (p : L) a _ _ roots hp hd h hne v u

end Q484.Signed
