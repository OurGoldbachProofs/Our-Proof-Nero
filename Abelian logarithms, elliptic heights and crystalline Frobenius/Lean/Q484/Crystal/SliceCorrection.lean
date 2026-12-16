import Mathlib

namespace Q484.Crystal
open Matrix IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem slice_matrix_unit (A : Matrix (Fin 5) (Fin 5) R)
    (h : Function.Injective ((A.map (residue R)).mulVec)) : IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det A).mpr
  have hd : (residue R) A.det ≠ 0 := by
    rw [RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp h)).ne_zero
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hd

private lemma slice_mul_mem (A : Matrix (Fin 5) (Fin 5) R)
    (J : Ideal R) (v : Fin 5 → R) (hv : ∀ i, v i ∈ J) :
    ∀ i, (A *ᵥ v) i ∈ J := by
  intro i
  change (∑ j, A i j * v j) ∈ J
  apply J.sum_mem
  exact fun j _ => J.mul_mem_left (A i j) (hv j)

theorem slice_correction (A : Matrix (Fin 5) (Fin 5) R)
    (h : Function.Injective ((A.map (residue R)).mulVec))
    (I : Ideal R) (n : ℕ) (y : Fin 5 → R) (hy : ∀ i, y i ∈ I^n) :
    ∃ x : Fin 5 → R, (∀ i, x i ∈ I^n) ∧ A *ᵥ x = y ∧
      ∀ z : Fin 5 → R, (∀ i, (A *ᵥ z) i - y i ∈ I^(n+1)) →
        ∀ i, z i - x i ∈ I^(n+1) := by
  have hu := (Matrix.isUnit_iff_isUnit_det A).mp (slice_matrix_unit A h)
  refine ⟨A⁻¹ *ᵥ y, slice_mul_mem _ _ _ hy, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]
  · intro z hz
    have hm := slice_mul_mem A⁻¹ (I^(n+1)) (A *ᵥ z - y) hz
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hu,
      Matrix.one_mulVec] at hm
    exact hm

end Q484.Crystal
