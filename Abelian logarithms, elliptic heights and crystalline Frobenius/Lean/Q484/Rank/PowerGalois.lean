import Q484.Rank.ComponentDescent
import Q484.Rank.PowerTopology
import Q484.Geometry.Galois

namespace Q484.Rank
open Q484.Geometry
open scoped CategoryTheory.MonObj

/-- Galois invariance of the component used for the complement isogeny in
the rational chart. The coordinate equivalence is only additive, so we
specify continuity for its transported power topology. -/
theorem power_component_galois {K : Type} [Field K] [CharZero K]
    (A : AbelianVariety ℚ) (B : AbelianVariety K) {ι₁ : Type}
    (e : B.points ≃+ (ι₁ → A.pointsOver K))
    (hc : letI := powerTopology B e
          ∀ σ : K ≃ₐ[ℚ] K, Continuous (fun y : ι₁ → A.pointsOver K => σ • y))
    (v : ι₁ → A.points) :
    let x := fun i => A.extend K (v i)
    letI := powerTopology B e
    let C := componentIn (pointClosure (AddSubgroup.zmultiples x)
      (powerTranslate B e) (powerNeg B e)) (powerTranslate B e) (powerNeg B e)
    ∀ σ : K ≃ₐ[ℚ] K, ∀ y ∈ C, σ • y ∈ C := by
  dsimp only
  letI := powerTopology B e
  intro σ
  let a : A.pointsOver K ≃+ A.pointsOver K :=
    { toFun := fun z => σ • z
      invFun := fun z => σ⁻¹ • z
      left_inv := fun z => inv_smul_smul σ z
      right_inv := fun z => smul_inv_smul σ z
      map_add' := fun z w => smul_add σ z w }
  exact pointwise_component_stable (powerTranslate B e) (powerNeg B e) (fun i => A.extend K (v i)) a
    (hc σ) (fun i => smul_extendPoints (E := A.variety) σ (v i))

end Q484.Rank


