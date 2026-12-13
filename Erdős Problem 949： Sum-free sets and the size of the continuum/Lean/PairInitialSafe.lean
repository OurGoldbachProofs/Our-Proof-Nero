import PairProfile
import PairInitial
namespace E949.History
open E949.Ranked E949.Restriction.Padding
variable {α : Type} [LinearOrder α] [OrderBot α]
    {X : Frame α} {side : X.coord → Option Bool} {ξ η : X.coord}
    {A B : Set (X.coord → ℚ)} {x y : X.coord → ℚ}

theorem mixedP_initial (g : InitialGeometry X.ht X.pair side A B x y ξ η)
    (spec : X.spectrum = initialSpectrum A B x y side) : MixedPSafe X id side ξ y := by
  intro p j _ _ profile avoid pj w hw z hz eq wj zj
  rw [spec] at avoid hw hz
  obtain ⟨a,_,scale⟩ := profile.centre.scale
  refine g.initial_pair (a := a) hw hz eq wj zj pj profile.centre.right profile.mixed ?_ avoid
  intro i hi
  by_cases ne : p i ≠ 0
  · exact scale i hi ne
  have hy : y i = 0 := by
    by_contra h
    obtain ⟨k,hk,pk⟩ := profile.complete i hi h
    change k = i at hk
    subst k
    exact ne pk
  rw [hy,mul_zero]
  exact not_not.mp ne

#print axioms mixedP_initial
end E949.History

