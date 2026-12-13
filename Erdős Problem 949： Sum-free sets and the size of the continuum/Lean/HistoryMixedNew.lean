import HistoryMixedNewCentre
import HistoryMixedNewCollision

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

variable {I : Frame α} {src : X.coord → I.coord} {side : I.coord → Option Bool}
  {A B : Set (I.coord → ℚ)} {x y : I.coord → ℚ} {xi eta : I.coord}


/-- R001 §3: a split of an initial mixed danger centre is never a test
    point of another oriented witness, regardless of the height of its mark. -/
theorem no_mixed_new
    (g : InitialGeometry I.ht I.pair side A B x y xi eta)
    (initial : I.spectrum = initialSpectrum A B x y side)
    (gi : Good (full I))
    (cross : ∀ i, side i = some false → ∀ j, side j = some true →
      ∀ r, side r = none → I.ht r ≤ rank I.ht I.pair {i,j})
    (origins : HasOrigins I X src side)
    {edge : X.coord → X.coord → Prop}
    (valid : Valid X edge src (admissibleSources side xi)) (gx : Good (full X))
    {p : X.coord → ℚ} {j : X.coord} {U : Set (X.coord → ℚ)}
    (danger : Danger X p j U) (mix : Mixed (side ∘ src) p)
    (copy : ∃ e : Embedding I X src, LiftedDanger I X e.f e.send p j U)
    (D : Twin l r)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True
      (rank Y.ht Y.pair (active (left '' U))))
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (ne : l j ≠ r j)
    (spec : Y.spectrum = (left '' X.spectrum ∪ right '' X.spectrum) ∪
      {left p + right p, -(left p + right p)})
    {V : Set (Y.coord → ℚ)} {q d : Y.coord → ℚ} {k : Y.coord} {c : ℚ}
    (h : OrientedPair Y.ht Y.pair Y.spectrum V q d k c) :
    ¬ ∃ w ∈ tests q V d, w = left p + right p ∨ w = -(left p + right p) := by
  intro new
  obtain ⟨v,a,C⟩ := mixed_collision D T hl hr bl br ne danger.1 spec h new
  obtain ⟨sj,upper,⟨z,sz,pz,uz⟩,single,⟨scale,ps⟩⟩ :=
    mixed_centre_profile g initial gi cross mix copy
  have fixed : l z = r z := by
    apply T.low trivial _ (Set.mem_univ _)
    apply ht_le_rank
    rw [hl.active_image]
    exact Finset.mem_image.mpr ⟨z,uz,rfl⟩
  refine no_collision C valid (valid.danger gx danger) danger.1 sj upper g.left
    ⟨z,sz,pz,fixed⟩ single ?_ ?_
  · intro w hw mw
    exact same_mixed_height (origins w hw mw)
  · intro w hw mw i pi si wj wi uj ui
    obtain ⟨b,ws⟩ := mixed_unique_scale g initial gi cross (origins w hw mw)
    rw [ws j wj sj uj,ws i wi si ui,ps i pi si,ps j danger.1 sj]
    ring

#print axioms no_mixed_new
end E949.History
