import Q484.Rank.TangentFan
import Q484.Spread.ChartDual

namespace Q484.Rank
open Q484.Geometry Q484.Local Q484.Spread CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

variable (A P : AbelianVariety ℚ) {I : Type}
  (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
  (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))
  (d : I → lieSpace P.variety P.origin →ₗ[ℚ] lieSpace A.variety A.origin)
  (hd : ∀ i v, tangentPoint (d i v) = tangentPoint v ≫ (π i).left)

include h hd in
theorem liePower_bijective : Function.Bijective (LinearMap.pi d) := by
  constructor
  · intro v w hvw
    let X := Over.mk (dualProjection ℚ)
    let u (x : lieSpace P.variety P.origin) : X ⟶ P.variety :=
      Over.homMk (tangentPoint x) (tangentPoint_base x)
    have he : u v = u w := by
      apply Fan.IsLimit.hom_ext h
      intro i
      apply Over.OverMorphism.ext
      change tangentPoint v ≫ (π i).left = tangentPoint w ≫ (π i).left
      rw [← hd, ← hd]
      exact congrArg tangentPoint (congrFun hvw i)
    exact tangentPoint_injective (congrArg (fun f : X ⟶ P.variety => f.left) he)
  · intro v
    obtain ⟨w, hb, hz, hp⟩ := tangentFan A P π h v
    obtain ⟨x, hx⟩ := tangentPoint_exists (A := P.variety) (e := P.origin) w hz hb
    refine ⟨x, funext fun i => ?_⟩
    change d i x = v i
    apply tangentPoint_injective
    rw [hd, hx, hp]

def liePower : (I → lieSpace A.variety A.origin) ≃ₗ[ℚ] lieSpace P.variety P.origin :=
  (LinearEquiv.ofBijective (LinearMap.pi d) (liePower_bijective A P π h d hd)).symm

theorem liePower_proj (v : I → lieSpace A.variety A.origin) (i : I) :
    d i (liePower A P π h d hd v) = v i :=
  congrFun ((liePower A P π h d hd).symm_apply_apply v) i

end
end Q484.Rank
