import Q484.Rank.BaseExt
import Q484.Rank.GeometricStable

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

variable (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]

theorem base_invariant [IsReduced (baseOver A K).left]
    (hd : Dense (Set.range (baseSupport A K)))
    (s : AddMonoid.End (A.pointsOver K))
    (u : schemePoints A.variety (baseOver A K))
    (hu : ∀ x : A.pointsOver K, s x = restrictPoints A.variety (baseSection A K x) u)
    (hs : ∀ (σ : K ≃ₐ[ℚ] K) x, s (σ • x) = σ • s x)
    (σ : K ≃ₐ[ℚ] K) :
    (baseConjugation A K σ).left ≫ u.toMul.left = u.toMul.left := by
  refine congrArg (fun z : schemePoints A.variety (baseOver A K) => z.toMul.left)
    (base_ext A K hd (restrictPoints A.variety (baseConjugation A K σ) u) u ?_)
  intro x
  change Additive.ofMul (baseSection A K x ≫ baseConjugation A K σ ≫ u.toMul) = _
  rw [← Category.assoc, ← baseSection_conjugation, Category.assoc]
  change σ • restrictPoints A.variety (baseSection A K (σ⁻¹ • x)) u = _
  rw [← hu, ← hu, ← hs, smul_inv_smul]

theorem invariant_on_fields
    (f : (baseOver A K).left ⟶ A.variety.left)
    (hi : ∀ σ : K ≃ₐ[ℚ] K, (baseConjugation A K σ).left ≫ f = f)
    (Ω : Type) [Field Ω]
    (hemb : ∀ a b : Spec (.of Ω) ⟶ Spec (.of K),
      ∃ σ : K ≃ₐ[ℚ] K, a ≫ (galoisArrow σ).left = b)
    (a b : Spec (.of Ω) ⟶ (baseOver A K).left)
    (hab : a ≫ pullback.fst A.variety.hom (fieldSpecMap ℚ K) =
      b ≫ pullback.fst A.variety.hom (fieldSpecMap ℚ K)) :
    a ≫ f = b ≫ f := by
  obtain ⟨σ, hσ⟩ := hemb (a ≫ pullback.snd _ _) (b ≫ pullback.snd _ _)
  have he : a ≫ (baseConjugation A K σ).left = b := by
    change a ≫ baseGaloisMap A K σ⁻¹ = b
    apply pullback.hom_ext
    · rw [Category.assoc, baseGaloisMap, pullback.lift_fst]
      exact hab
    · rw [Category.assoc, baseGaloisMap, pullback.lift_snd, inv_inv, ← Category.assoc]
      exact hσ
  exact (congrArg (fun z => a ≫ z) (hi σ).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ f) he))

end
end Q484.Rank

