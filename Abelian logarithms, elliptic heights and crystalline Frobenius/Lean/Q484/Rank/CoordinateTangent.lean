import Q484.Rank.TangentProjections
import Q484.Rank.EndRing

namespace Q484.Rank
open CategoryTheory Q484.Geometry Q484.Spread
open scoped CategoryTheory.MonObj
noncomputable section

variable (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    {ρ : Type} [Fintype ρ] (D : A.parameters ρ) (hD : A.goodParameters D)
    (s : endRing A K)

def coordinateTangent : Module.End ℚ (ρ → ℚ) := by
  letI : IsMonHom (Classical.choose s.property) := (Classical.choose_spec s.property).1
  let L := LinearEquiv.ofBijective (chartDerivative D) hD.2
  exact L.toLinearMap.comp
    ((tangentProjection A A (Classical.choose s.property)).comp L.symm.toLinearMap)

theorem coordinateTangent_eval (v : lieSpace A.variety A.origin) (j : ρ) :
    letI : IsMonHom (Classical.choose s.property) := (Classical.choose_spec s.property).1
    coordinateTangent A K D hD s (fun i => Lie.eval A.variety A.origin v (D.germ i)) j =
      Lie.eval A.variety A.origin v
        (localPull (X := A.variety) (Y := A.variety) (e := A.origin) (d := A.origin)
          (Classical.choose s.property).left
          (tangentProjection_origin A A (Classical.choose s.property)) (D.germ j)) := by
  letI : IsMonHom (Classical.choose s.property) := (Classical.choose_spec s.property).1
  let L := LinearEquiv.ofBijective (chartDerivative D) hD.2
  change Lie.eval A.variety A.origin
    (tangentProjection A A (Classical.choose s.property) (L.symm (L v))) (D.germ j) = _
  rw [L.symm_apply_apply]
  exact tangentProjection_eval A A (Classical.choose s.property) v (D.germ j)

end
end Q484.Rank
