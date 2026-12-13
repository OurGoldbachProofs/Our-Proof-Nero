import DangerProjection
import MixedTests
import HistoryPadding

namespace E949.Ranked
open E949.Restriction.Padding
open scoped Classical
noncomputable section

namespace InitialGeometry
variable {α : Type} [LinearOrder α] [OrderBot α] {X : Frame α}
    {side : X.coord → Option Bool} {A B U : Set (X.coord → ℚ)}
    {x y q : X.coord → ℚ} {ξ η k : X.coord}
    (g : InitialGeometry X.ht X.pair side A B x y ξ η)
include g

theorem mixed_centre
    (spec : X.spectrum = initialSpectrum A B x y side)
    (good : Good (⟨X,Set.univ⟩ : State α))
    (cross : ∀ i, side i = some false → ∀ j, side j = some true →
      ∀ r, side r = none → X.ht r ≤ rank X.ht X.pair {i,j})
    (danger : Danger X q k U) (m : Mixed side q) :
    side k = some true ∧ ξ ∈ active U ∧
    (∀ j, side j = some true → j ∉ active U) ∧
    (∃ a : ℚ, a ≠ 0 ∧ ∀ i, side i = some false → q i = a*x i) ∧
    (∃ b : ℚ, b ≠ 0 ∧ ∀ i, side i = some true → q i = b*y i) ∧
    (∀ u ∈ U, ∃ b : ℚ, ∀ i, side i = some false → u i = b*x i) ∧
    (∀ i, side i = some false → x i ≠ 0 → i ∈ active U) := by
  obtain ⟨mark,small,ne,finite,points,neg,_,z,t,a,b,hz,ht,diff⟩ := danger
  letI : Fintype U := finite.fintype
  obtain ⟨d,hd,c,γ,_,pos,lt,out,eq,_,_,formula⟩ :=
    lemma_one X.ht X.pair (S := X.spectrum) good.2.2 good.1 good.2.1
      mark small ne points neg (dyHull_mix.mpr ⟨a,hz⟩) (dyHull_mix.mpr ⟨b,ht⟩) diff
  have pair : OrientedPair X.ht X.pair (initialSpectrum A B x y side) U q d k c := by
    rw [← spec]
    exact ⟨mark,small,ne,points,hd,pos,lt,out⟩
  have cover : ∀ i, q i ≠ 0 → d i ≠ 0 ∨ ∃ u ∈ U, (q+u) i ≠ 0 := by
    intro i hi
    by_contra! e
    exact hi ((eq i).mp e).1
  have mix := mixed_test pair cross cover m
  obtain ⟨use,sk,noR,_⟩ := g.location pair mix
  exact ⟨sk,use,noR,g.mixed_projections pair formula mix m⟩

#print axioms mixed_centre
end InitialGeometry
end
end E949.Ranked

