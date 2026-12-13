import DangerReplacement
import HistoryPadding

namespace E949.Ranked
open E949.Restriction.Padding
open scoped Classical
noncomputable section

theorem mixed_neg {ι : Type} {side : ι → Option Bool} {t : ι → ℚ} :
    Mixed side (-t) ↔ Mixed side t := by
  simp only [Mixed,Pi.neg_apply,ne_eq,neg_eq_zero]

namespace InitialGeometry
variable {α : Type} [LinearOrder α] [OrderBot α] {X : Frame α}
    {side : X.coord → Option Bool} {A B U : Set (X.coord → ℚ)}
    {x y q : X.coord → ℚ} {ξ η k : X.coord}
    (g : InitialGeometry X.ht X.pair side A B x y ξ η)
include g

/-- The mixed test may be the difference or a translated offset. In the
first case reversing the chosen orientation also reverses the original
difference. The returned witness always uses the same center and marker. -/
theorem pure_return
    (spec : X.spectrum = initialSpectrum A B x y side)
    (good : Good (⟨X,Set.univ⟩ : State α))
    (agree : ∀ u : X.coord → ℚ, (∀ i, side i ≠ none → u i = 0) → (u ∈ A ↔ u ∈ B))
    (danger : Danger X q k U) (pure : ¬ Mixed side q) :
    ∃ V, Danger {X with spectrum := A ∪ B} q k V ∧
      rank X.ht X.pair (active V) ≤ rank X.ht X.pair (active U) ∧
      (V = U ∨ active V ⊆ rootCoords side) := by
  have sub : A ∪ B ⊆ X.spectrum := by
    rw [spec]
    exact fun _ h => Or.inl h
  have old : ∀ v ∈ X.spectrum, ¬ Mixed side v → v ∈ A ∪ B := by
    rw [spec]
    intro v hv nm
    by_cases he : ∀ i, side i = some true → v i = 0
    · exact Or.inl ((initial_left side g.rb agree g.lx g.right g.useRight he).mp hv)
    push Not at he
    obtain ⟨j,hj,ne⟩ := he
    have right : ∀ i, side i = some false → v i = 0 := by
      intro i hi
      by_contra hn
      exact nm ⟨⟨i,hi,hn⟩,⟨j,hj,ne⟩⟩
    exact Or.inr ((initial_right side g.la agree g.symB g.ry g.left g.useLeft g.closed right).mp hv)
  obtain ⟨mark,small,ne,finite,points,neg,dbl,z,t,a,b,hz,ht,diff⟩ := danger
  by_cases mix : Mixed side (z-t) ∨ ∃ u ∈ U, Mixed side (q+u)
  · letI : Fintype U := finite.fintype
    obtain ⟨d,hd,c,γ,orient,pos,lt,out,_,total,_,formula⟩ :=
      lemma_one X.ht X.pair (S := X.spectrum) good.2.2 good.1 good.2.1
        mark small ne points neg (dyHull_mix.mpr ⟨a,hz⟩) (dyHull_mix.mpr ⟨b,ht⟩) diff
    have pair : OrientedPair X.ht X.pair (initialSpectrum A B x y side) U q d k c := by
      rw [← spec]
      exact ⟨mark,small,ne,points,hd,pos,lt,out⟩
    have mixed : Mixed side d ∨ ∃ u ∈ U, Mixed side (q+u) := by
      apply mix.imp _ id
      intro hm
      rcases orient with e|e
      · rwa [e]
      · rwa [e,← neg_sub z t,mixed_neg]
    obtain ⟨w,_,zero,db,mapped,root,lower⟩ := g.replacement pair total formula mixed pure
    have orig : z-t ∈ B := by
      rcases orient with e|e
      · rwa [← e]
      · rw [← neg_sub t z,← e]
        exact g.symB _ db
    refine ⟨replaceMap ξ x w '' U,?_,lower.le,Or.inr root⟩
    refine ⟨mark,lower.trans small,ne.image _,finite.image _,?_,
      fun h => neg (sub h),fun h => dbl (sub h),
      _,_,a,b,hz.replace_map x w zero,ht.replace_map x w zero,?_⟩
    · rintro _ ⟨u,hu,rfl⟩
      exact Or.inr (mapped u hu)
    · change replaceMap ξ x w z - replaceMap ξ x w t ∈ A ∪ B
      rw [replace_sub x w (g.rb _ orig ξ g.left)]
      exact Or.inr orig
  · push Not at mix
    refine ⟨U,?_,le_rfl,Or.inl rfl⟩
    exact ⟨mark,small,ne,finite,fun u hu => old _ (points u hu) (mix.2 u hu),
      fun h => neg (sub h),fun h => dbl (sub h),z,t,a,b,hz,ht,old _ diff mix.1⟩

#print axioms pure_return
end InitialGeometry
end
end E949.Ranked

