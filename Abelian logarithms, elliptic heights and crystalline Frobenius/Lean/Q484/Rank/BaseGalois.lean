import Q484.Rank.BaseSupport
import Q484.Geometry.Galois

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

noncomputable section
variable (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]

def baseGaloisMap (σ : K ≃ₐ[ℚ] K) :
    pullback A.variety.hom (fieldSpecMap ℚ K) ⟶
      pullback A.variety.hom (fieldSpecMap ℚ K) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (galoisArrow σ⁻¹).left) (by
    have hw : (galoisArrow σ⁻¹).left ≫ fieldSpecMap ℚ K = fieldSpecMap ℚ K :=
      Over.w (galoisArrow σ⁻¹)
    rw [Category.assoc, hw, pullback.condition])

theorem baseLift_galois (σ : K ≃ₐ[ℚ] K) (x : A.pointsOver K) :
    baseLift A K (σ • x) = (galoisArrow σ).left ≫ baseLift A K x ≫ baseGaloisMap A K σ := by
  have hi : (galoisArrow σ).left ≫ (galoisArrow σ⁻¹).left = 𝟙 (Spec (.of K)) := by
    change (galoisArrow σ ≫ galoisArrow σ⁻¹).left = _
    rw [← galoisArrow_mul, mul_inv_cancel, galoisArrow_one]
    rfl
  apply pullback.hom_ext
  · simp only [baseLift, baseGaloisMap, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [baseLift, baseGaloisMap, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]
    exact hi.symm.trans (congrArg (fun f => (galoisArrow σ).left ≫ f)
      (Category.id_comp (galoisArrow σ⁻¹).left).symm)

theorem base_galois_continuous (σ : K ≃ₐ[ℚ] K) :
    letI := baseTopology A K
    Continuous (fun x : A.pointsOver K => σ • x) := by
  apply base_continuous A K _ (baseGaloisMap A K σ)
  intro x
  unfold baseSupport
  rw [baseLift_galois]
  have he : (galoisArrow σ).left (⊥ : PrimeSpectrum K) = (⊥ : PrimeSpectrum K) :=
    Subsingleton.elim (α := PrimeSpectrum K) _ _
  exact congrArg (fun z => baseGaloisMap A K σ (baseLift A K x z)) he

end
end Q484.Rank

