import Q484.Crystal.IntegerFine
import Q484.Signed.Frobenius

namespace Q484.Signed
open MvPolynomial Q484.Crystal
variable {ι F L : Type*} [Field F] [Field L] [Algebra F L]

theorem matrixField_entry (F : Type*) [Field F] [Algebra F L]
    (T : Matrix (Fin 2) (Fin 2) L) (i j : Fin 2) : T i j ∈ matrixField F T :=
  IntermediateField.subset_adjoin F _ ⟨(i,j), rfl⟩

theorem matrixField_crystal_scale (F : Type*) [Field F] [Algebra F L]
    (T φ : Matrix (Fin 2) (Fin 2) L) (p : ℕ) (hp : (p : L) ≠ 0)
    (hφ : φ = (p : L)⁻¹ • T) : matrixField F T = matrixField F φ := by
  subst φ
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j⟩, rfl⟩
    have h := (matrixField F ((p : L)⁻¹ • T)).mul_mem
      ((matrixField F ((p : L)⁻¹ • T)).natCast_mem p)
      (matrixField_entry F ((p : L)⁻¹ • T) i j)
    simp only [Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hp] at h
    exact h
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j⟩, rfl⟩
    exact (matrixField F T).mul_mem ((matrixField F T).inv_mem
      ((matrixField F T).natCast_mem p)) (matrixField_entry F T i j)

theorem fine_crystal_scale (q : ι → L) (h : Sym2 ι → L)
    (T φ : Matrix (Fin 2) (Fin 2) L) (p : ℕ) (hp : (p : L) ≠ 0)
    (hφ : φ = (p : L)⁻¹ • T)
    (hi : AlgebraicIndependent (matrixField F T) (Sum.elim q h)) :
    AlgebraicIndependent (matrixField F φ) (Sum.elim q h) ∧
    ∃ α β : matrixField F φ, (α : L) = φ 0 0 ∧ (β : L) = φ 1 0 ∧
      (α : L) = T 0 0 / (p : L) ∧ (β : L) = T 1 0 / (p : L) := by
  constructor
  · rw [← matrixField_crystal_scale F T φ p hp hφ]
    exact hi
  · refine ⟨⟨_, matrixField_entry F φ 0 0⟩, ⟨_, matrixField_entry F φ 1 0⟩, rfl, rfl, ?_, ?_⟩
    all_goals simp [hφ, div_eq_mul_inv, mul_comm]

end Q484.Signed
