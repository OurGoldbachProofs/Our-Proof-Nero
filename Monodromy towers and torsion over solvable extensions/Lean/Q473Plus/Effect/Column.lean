import Q473Plus.Effect.OrderBound
namespace Q473Plus.Effect.Coleman
open Q473.Polar Matrix
variable {R : Type*} [NormedRing R] [NormedSpace ℚ R]

def columnMap (F : Matrix (Fin 4) (Fin 4) R) : (Fin 4 → R) →+ (Fin 4 → R) where
  toFun := F.mulVec
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add _

def columnIso (F H : Matrix (Fin 4) (Fin 4) R) (fh : F*H = 1) (hf : H*F = 1) :
    (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R) where
  toLinearMap := (columnMap F).toRatLinearMap
  invFun := H.mulVec
  left_inv x := by
    change H *ᵥ (F *ᵥ x) = x
    rw [Matrix.mulVec_mulVec,hf,Matrix.one_mulVec]
  right_inv x := by
    change F *ᵥ (H *ᵥ x) = x
    rw [Matrix.mulVec_mulVec,fh,Matrix.one_mulVec]

theorem column_mem (L : Subring R) (F : Matrix (Fin 4) (Fin 4) R)
    (h : ∀ i j, F i j ∈ L) (x : Fin 4 → R) (hx : x ∈ fourIntegral L.toAddSubgroup) :
    F *ᵥ x ∈ fourIntegral L.toAddSubgroup := by
  intro i
  change (∑ j, F i j * x j) ∈ L
  exact L.sum_mem (fun j _ => L.mul_mem (h i j) (hx j))

theorem column_preserves (L : Subring R) (F H : Matrix (Fin 4) (Fin 4) R)
    (fh : F*H = 1) (hf : H*F = 1) (f : ∀ i j, F i j ∈ L) (h : ∀ i j, H i j ∈ L)
    (x : Fin 4 → R) :
    columnIso F H fh hf x ∈ fourIntegral L.toAddSubgroup ↔ x ∈ fourIntegral L.toAddSubgroup := by
  constructor
  · intro hx
    have hy := column_mem L H h (F *ᵥ x) hx
    rwa [Matrix.mulVec_mulVec,hf,Matrix.one_mulVec] at hy
  · exact column_mem L F f x

variable [StarRing R]

def square (x : Fin 4 → R) : R := ∑ i, star (x i) * x i

theorem energy_trace (tr : R →+ ℝ) (norm : ∀ u : R, ‖u‖^2 = tr (star u * u))
    (x : Fin 4 → R) : energy x = tr (square x) := by
  simp only [energy, square, map_sum, norm]

theorem column_isometry (L : Subring R) (tr : R →+ ℝ)
    (norm : ∀ u : R, ‖u‖^2 = tr (star u * u))
    (U T : (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R))
    (F H : Matrix (Fin 4) (Fin 4) R) (fh : F*H = 1) (hf : H*F = 1)
    (f : ∀ i j, F i j ∈ L) (h : ∀ i j, H i j ∈ L)
    (polar : ∀ x, square (T (F *ᵥ x)) = square (U x)) :
    ∃ g : (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R),
      (∀ x, g x ∈ fourIntegral L.toAddSubgroup ↔ x ∈ fourIntegral L.toAddSubgroup) ∧
      ∀ x, energy (T (g x)) = energy (U x) := by
  refine ⟨columnIso F H fh hf, column_preserves L F H fh hf f h, fun x => ?_⟩
  rw [energy_trace tr norm, energy_trace tr norm]
  exact congrArg tr (polar x)

end Q473Plus.Effect.Coleman

