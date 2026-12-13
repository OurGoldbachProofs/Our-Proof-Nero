import OriginalShapeBridge
import PairProfile
import HistoryLocatedMixed

namespace E949.History
open E949.Ranked E949.Restriction.Padding
open scoped Classical
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α]
    {I X : Frame α} {src : X.coord → I.coord} {side : I.coord → Option Bool}
    {A B : Set (I.coord → ℚ)} {x y : I.coord → ℚ} {ξ ζ η : I.coord}
    {p : X.coord → ℚ} {j : X.coord} {U : Set (X.coord → ℚ)}

theorem Located.pair_profile (loc : Located I X src side)
    (seed : Seed I.ht I.pair I.closure side x y ξ ζ)
    (g : InitialGeometry I.ht I.pair side A B x y ξ η)
    (spec : I.spectrum = initialSpectrum A B x y side)
    (goodI : Good (full I))
    (cross : ∀ i, side i = some false → ∀ j, side j = some true →
      ∀ r, side r = none → I.ht r ≤ rank I.ht I.pair {i,j})
    {edge : X.coord → X.coord → Prop}
    (valid : Valid X edge src (admissibleSources side ξ)) (goodX : Good (full X))
    (danger : Danger X p j U) (mixed : Mixed (side ∘ src) p) :
    PairProfile X src side ξ y p j := by
  obtain ⟨e,lifted⟩ := loc.mixed valid goodX danger mixed
  obtain ⟨centre,cover⟩ := e.lifted_centre seed g spec goodI cross lifted mixed
  obtain ⟨_,_,_,complete⟩ := e.lifted_scale g spec goodI cross lifted mixed
  exact ⟨centre,mixed,complete,cover⟩

#print axioms Located.pair_profile
end
end E949.History

