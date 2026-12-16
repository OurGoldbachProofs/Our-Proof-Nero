import Q484.Curve.CurveDualEval
import Q484.TangentBase.Points
import Q484.Rank.LieDimension

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local Q484.TangentBase Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
variable {F : Type} [Field F] (A : AbelianVariety F) {g : ℕ}
  (C : A.parameters (Fin g)) (good : A.goodParameters C)

set_option maxHeartbeats 1500000 in
include good in
theorem all_dual_points_of_coordinates
    (U : A.variety.left.Opens) (hU : IsAffineOpen U) (he : pointSupport A.variety A.origin ∈ U)
    (t : Fin g → Γ(A.variety.left,U)) (P : DualPoint A.variety A.origin → Prop)
    (full : ∀ w : Fin g → F, ∃ q : DualPoint A.variety A.origin, P q ∧
      ∃ h : ⊤ ≤ q.val ⁻¹ᵁ U, ∀ j, (curveDualEval U q.val h (t j)).snd = w j) :
    ∀ q, P q := by
  let T : lieSpace A.variety A.origin →ₗ[F] (Fin g → F) :=
    LinearMap.pi (fun i => (LinearMap.proj
      (A.variety.left.presheaf.germ U (pointSupport A.variety A.origin) he (t i))).comp
      (Lie.eval A.variety A.origin))
  have hT : ∀ w, ∃ v, P (tangentEquiv A.variety A.origin v) ∧ T v = w := by
    intro w
    obtain ⟨q,hq,h,hval⟩ := full w
    refine ⟨(tangentEquiv A.variety A.origin).symm q,by simpa using hq,?_⟩
    funext j
    exact (tangentEquiv_symm_section q U hU he h (t j)).symm.trans (hval j)
  let S := T.comp (lieParameterEquiv A C good).symm.toLinearMap
  have hs : Function.Surjective S := by
    intro w
    obtain ⟨v,_,hv⟩ := hT w
    exact ⟨lieParameterEquiv A C good v,by simpa [S] using hv⟩
  have hi : Function.Injective S := (LinearMap.injective_iff_surjective).mpr hs
  intro q
  obtain ⟨u,rfl⟩ := (tangentEquiv A.variety A.origin).surjective q
  obtain ⟨v,hv,heq⟩ := hT (T u)
  have h : v = u := (lieParameterEquiv A C good).injective
    (hi (by simpa [S] using heq))
  rwa [← h]

end
end Q484.Curve
