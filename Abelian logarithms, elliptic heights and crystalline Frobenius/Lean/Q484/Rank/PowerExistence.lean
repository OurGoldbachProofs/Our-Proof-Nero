import Q484.Rank.PowerObject
import Q484.Rank.PowerProper
import Q484.Rank.PowerConnected

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

theorem existsAbelianPower {K : Type} [Field K] (A : AbelianVariety K) (I : Type) [Fintype I] :
    ∃ (P : AbelianVariety K) (π : I → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) ∧ Nonempty (IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π)) := by
  obtain ⟨X, g, c, π, hm, ⟨h⟩⟩ := powerObject A I
  letI := powerSmooth A X π h
  let P : AbelianVariety K :=
    { variety := X
      group := g
      comm := c
      smooth := powerSmooth A X π h
      proper := powerProper A X π h
      connected := powerConnected A X π h }
  exact ⟨P,π,hm,⟨h⟩⟩

end Q484.Rank
