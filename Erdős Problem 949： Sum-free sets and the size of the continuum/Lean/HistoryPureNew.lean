import HistoryPureNewCore
namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical
variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord} {left right : (X.coord → ℚ) → (Y.coord → ℚ)}
    {source : X.coord → σ} {kind : σ → Option Bool} {xi : σ}

theorem pure_new_tests
    (D : Twin l r) {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True level)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    {p : X.coord → ℚ} {j : X.coord} (ne : l j ≠ r j) (marked : p j ≠ 0)
    (spec : Y.spectrum = (left '' X.spectrum ∪ right '' X.spectrum) ∪
      {left p + right p, -(left p + right p)})
    (tag : kind xi = some false)
    (info : ∀ v ∈ X.spectrum, Mixed (kind ∘ source) v → MixedFacts X source kind xi v)
    (pureP : ¬ Mixed (kind ∘ source) p)
    {edge : Y.coord → Y.coord → Prop}
    (valid : Valid Y edge (source ∘ D.fold) (admissibleSources kind xi))
    {U : Set (Y.coord → ℚ)} {q d : Y.coord → ℚ} {k : Y.coord} {c : ℚ}
    (h : OrientedPair Y.ht Y.pair Y.spectrum U q d k c)
    (new : ∃ w ∈ tests q U d, w = left p + right p ∨ w = -(left p + right p)) :
    ∀ w ∈ tests q U d, ¬ Mixed (kind ∘ source ∘ D.fold) w := by
  let t := left p + right p
  have support : ∀ i, t i ≠ 0 → p (D.fold i) ≠ 0 := by
    intro i hi h0
    have lz : left p i = 0 := by
      by_cases h' : i ∈ Set.range l
      · obtain ⟨a,rfl⟩ := h'
        rw [D.left] at h0
        rwa [hl.1]
      · exact hl.2 _ _ h'
    have rz : right p i = 0 := by
      by_cases h' : i ∈ Set.range r
      · obtain ⟨a,rfl⟩ := h'
        rw [D.right] at h0
        rwa [hr.1]
      · exact hr.2 _ _ h'
    exact hi (by simp [t,lz,rz])
  have pn : ¬ Mixed (kind ∘ source ∘ D.fold) t := by
    rintro ⟨⟨a,sa,ha⟩,⟨b,sb,hb⟩⟩
    exact pureP ⟨⟨D.fold a,sa,support a ha⟩,⟨D.fold b,sb,support b hb⟩⟩
  obtain ⟨_,_,b,_,zero,offset,fixed⟩ := new_geometry D T hl hr ne marked spec h new
  obtain ⟨v,hv,sign⟩ := new
  intro w hw mix
  have wm : w ∈ Y.spectrum := by
    rcases hw with rfl|⟨u,hu,rfl⟩
    · exact h.diff
    · exact h.points _ hu
  have wn : w ≠ t := fun he => pn (he ▸ mix)
  have wo : w ≠ -t := by
    intro he
    obtain ⟨⟨a,sa,ha⟩,⟨i,si,hi⟩⟩ := mix
    rw [he,Pi.neg_apply,neg_ne_zero] at ha hi
    exact pn ⟨⟨a,sa,ha⟩,⟨i,si,hi⟩⟩
  have facts : MixedFacts Y (source ∘ D.fold) kind xi w := by
    have m := wm
    rw [spec] at m
    rcases m with (le|ri)|s
    · exact MixedFacts.lift tag info bl hl D.left le mix
    · exact MixedFacts.lift tag info br hr D.right ri mix
    · exact False.elim ((show w = t ∨ w = -t from s).elim wn wo)
  have common : ∀ i ∉ active U, w i ≠ 0 ↔ t i ≠ 0 := by
    intro i hi
    refine ((test_common h hi hw).trans (test_common h hi hv).symm).trans ?_
    rcases sign with rfl|rfl
    · exact Iff.rfl
    · exact neg_ne_zero
  have tm : t ∈ Y.spectrum := by
    rw [spec]
    exact Or.inr (Or.inl rfl)
  exact pure_new_conflict D T hl hr ne marked tag valid h facts b (zero w hw wn wo) offset
    (fun i hi => fixed i hi w hw) common pn wm tm ((test_common h h.marked_outside hw).mpr h.mark)

#print axioms pure_new_tests
end E949.History
