import Q484.Rank.LiePower
import Q484.Rank.TangentProjections

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

theorem powerFiniteLie (A P : AbelianVariety ℚ) {I : Type} [Fintype I]
    (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))
    {ρ : Type} [Fintype ρ] (D : A.parameters ρ) (hD : A.goodParameters D) :
    FiniteDimensional ℚ (lieSpace P.variety P.origin) := by
  let e : lieSpace A.variety A.origin →ₗ[ℚ] (ρ → ℚ) :=
    { toFun := fun v i => Lie.eval A.variety A.origin v (D.germ i)
      map_add' := by
        intro v w
        funext i
        simp only [map_add, Pi.add_apply]
      map_smul' := by
        intro c v
        funext i
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
  letI : FiniteDimensional ℚ (lieSpace A.variety A.origin) :=
    FiniteDimensional.of_injective e hD.2.1
  let d := fun i => tangentProjection A P (π i)
  exact FiniteDimensional.of_injective (LinearMap.pi d)
    (liePower_bijective A P π h d (fun i => tangentProjection_point A P (π i))).1

end Q484.Rank
