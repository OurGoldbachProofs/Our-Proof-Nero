import Q484.Rank.BaseGalois
import Q484.Rank.BaseAction

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

noncomputable section
variable (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]

/-- Change the second projection while keeping the rational variety fixed. -/
def baseConjugation (σ : K ≃ₐ[ℚ] K) : baseOver A K ⟶ baseOver A K :=
  Over.homMk (baseGaloisMap A K σ⁻¹) (by
    change baseGaloisMap A K σ⁻¹ ≫ pullback.snd _ _ ≫ fieldSpecMap ℚ K =
      pullback.snd _ _ ≫ fieldSpecMap ℚ K
    have hw : (galoisArrow (σ⁻¹)⁻¹).left ≫ fieldSpecMap ℚ K = fieldSpecMap ℚ K :=
      Over.w (galoisArrow (σ⁻¹)⁻¹)
    unfold baseGaloisMap
    rw [pullback.lift_snd_assoc, Category.assoc, hw])

theorem baseSection_conjugation (σ : K ≃ₐ[ℚ] K) (x : A.pointsOver K) :
    galoisArrow σ ≫ baseSection A K (σ⁻¹ • x) =
      baseSection A K x ≫ baseConjugation A K σ := by
  apply Over.OverMorphism.ext
  change (galoisArrow σ).left ≫ baseLift A K (σ⁻¹ • x) =
    baseLift A K x ≫ baseGaloisMap A K σ⁻¹
  have hi : (galoisArrow σ).left ≫ (galoisArrow σ⁻¹).left = 𝟙 (Spec (.of K)) := by
    change (galoisArrow σ ≫ galoisArrow σ⁻¹).left = _
    rw [← galoisArrow_mul, mul_inv_cancel, galoisArrow_one]
    rfl
  rw [baseLift_galois, ← Category.assoc, hi]
  exact Category.id_comp (baseLift A K x ≫ baseGaloisMap A K σ⁻¹)

end
end Q484.Rank


