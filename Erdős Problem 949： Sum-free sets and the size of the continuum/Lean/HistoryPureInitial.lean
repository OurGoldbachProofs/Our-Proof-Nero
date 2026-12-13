import HistoryPureMove
import DangerReturn

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α] {I X : Frame α}
    {side : I.coord → Option Bool}
    {A B : Set (I.coord → ℚ)} {x y : I.coord → ℚ} {ξ η : I.coord}

theorem pure_same {p j U} {z t a b} (kind : X.coord → Option Bool)
    (danger : Danger X p j U) (hz : Mix p U z a) (ht : Mix p U t b) (hd : z-t ∈ X.spectrum)
    (no : ¬ ∃ w ∈ tests p U (z-t), Mixed kind w) :
    Danger (pureFrame X kind) p j U := by
  obtain ⟨mark,small,ne,finite,points,neg,dbl,_⟩ := danger
  exact ⟨mark,small,ne,finite,fun u hu =>
    ⟨points u hu,fun m => no ⟨_,Or.inr ⟨u,hu,rfl⟩,m⟩⟩,
    fun h => neg h.1,fun h => dbl h.1,z,t,a,b,hz,ht,⟨hd,fun m => no ⟨z-t,Or.inl rfl,m⟩⟩⟩

variable (g : InitialGeometry I.ht I.pair side A B x y ξ η)
    (spec : I.spectrum = initialSpectrum A B x y side)
    (agree : ∀ u : I.coord → ℚ, (∀ i, side i ≠ none → u i = 0) → (u ∈ A ↔ u ∈ B))
include g spec agree

theorem pure_initial_eq : I.spectrum ∩ {u | ¬ Mixed side u} = A ∪ B := by
  rw [spec]
  ext u
  constructor
  · rintro ⟨hu,nm⟩
    by_cases he : ∀ i, side i = some true → u i = 0
    · exact Or.inl ((initial_left side g.rb agree g.lx g.right g.useRight he).mp hu)
    push Not at he
    obtain ⟨j,hj,ne⟩ := he
    have right : ∀ i, side i = some false → u i = 0 := by
      intro i hi
      by_contra hn
      exact nm ⟨⟨i,hi,hn⟩,⟨j,hj,ne⟩⟩
    exact Or.inr ((initial_right side g.la agree g.symB g.ry g.left g.useLeft g.closed right).mp hu)
  · intro hu
    refine ⟨Or.inl hu, ?_⟩
    rintro ⟨⟨i,hi,ni⟩,⟨j,hj,nj⟩⟩
    rcases hu with ha|hb
    · exact nj (g.la _ ha j hj)
    · exact ni (g.rb _ hb i hi)

theorem pure_initial_frame :
    pureFrame I side = replaceSpectrum I (A ∪ B) := by
  unfold pureFrame
  rw [pure_initial_eq g spec agree]

/-- Lowering the old threshold numerically need not survive a relabelling
    of the outer coordinates. The marked initial coordinate separates the
    two ranks, so both strict comparisons survive in every copy. -/
theorem pure_initial_rank (good : Good (full I)) {p j U}
    (danger : Danger I p j U) (pureP : ¬ Mixed side p) :
    ∃ V, Danger (pureFrame I side) p j V ∧
      (V = U ∨ (rank I.ht I.pair (active V) < I.ht ξ ∧ ξ ∈ active U)) := by
  by_cases used : ξ ∈ active U
  · obtain ⟨V,dv,_,h⟩ := g.pure_return spec good agree danger pureP
    refine ⟨V, ?_, h.imp_right (fun sub => ⟨lt_of_le_of_lt (rank_mono I.ht I.pair sub) g.lowRoot,used⟩)⟩
    have he := pure_initial_eq g spec agree
    unfold pureFrame
    rw [he]
    exact dv
  · have d := danger
    obtain ⟨mark,small,ne,_,points,neg,_,z,t,a,b,hz,ht,diff⟩ := d
    refine ⟨U,pure_same side danger hz ht diff ?_, Or.inl rfl⟩
    rintro ⟨w,hw,m⟩
    obtain ⟨d,hd,c,orient,pos,lt,out,_⟩ :=
      ordered_witness I.ht I.pair (S := I.spectrum) good.2.2 good.1 good.2.1 mark small ne points neg hz ht diff
    have pair : OrientedPair I.ht I.pair (initialSpectrum A B x y side) U p d j c := by
      rw [← spec]
      exact ⟨mark,small,ne,points,hd,pos,lt,out⟩
    apply used
    apply (g.location pair ?_).1
    rcases hw with rfl|⟨u,hu,rfl⟩
    · left
      rcases orient with ⟨e,_⟩|⟨e,_⟩
      · rwa [e]
      · rwa [e,← neg_sub z t,mixed_opposite]
    · exact Or.inr ⟨u,hu,m⟩

#print axioms pure_initial_frame
#print axioms pure_initial_rank
end E949.History
