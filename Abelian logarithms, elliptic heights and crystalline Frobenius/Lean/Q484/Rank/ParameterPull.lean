import Q484.Rank.CoordinateTangent
import Q484.Rank.ChosenEnd
import Q484.Rank.PadicValues

namespace Q484.Rank
open CategoryTheory Q484.Geometry Q484.Spread
open scoped CategoryTheory.MonObj
noncomputable section

variable (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    {ρ : Type} [Fintype ρ] (D : A.parameters ρ) (s : endRing A K)

def parameterPull : A.parameters ρ := by
  letI : IsMonHom (Classical.choose s.property) := (Classical.choose_spec s.property).1
  exact pullChart (Y := A.variety) (d := A.origin) D (Classical.choose s.property).left
    (tangentProjection_origin A A (Classical.choose s.property))

theorem parameterPull_germ (j : ρ) :
    letI : IsMonHom (Classical.choose s.property) := (Classical.choose_spec s.property).1
    (parameterPull A K D s).germ j =
      localPull (X := A.variety) (Y := A.variety) (e := A.origin) (d := A.origin)
        (Classical.choose s.property).left
        (tangentProjection_origin A A (Classical.choose s.property)) (D.germ j) := by
  let inst : IsMonHom (Classical.choose s.property) := (Classical.choose_spec s.property).1
  exact (localPull_germ (Y := A.variety) (d := A.origin) D (Classical.choose s.property).left
    (tangentProjection_origin A A (Classical.choose s.property)) j).symm

theorem parameterPull_eval (hD : A.goodParameters D) (v : lieSpace A.variety A.origin) (j : ρ) :
    Lie.eval A.variety A.origin v ((parameterPull A K D s).germ j) =
      coordinateTangent A K D hD s (fun i => Lie.eval A.variety A.origin v (D.germ i)) j := by
  rw [parameterPull_germ]
  exact (coordinateTangent_eval A K D hD s v j).symm

theorem parameterPull_padicValues (p : ℕ) [Fact p.Prime] (x : A.pointsOver ℚ_[p]) :
    padicValues A p (parameterPull A K D s) x =
      padicValues A p D (chosenEnd A K ℚ_[p] s x) := by
  rfl

end
end Q484.Rank
