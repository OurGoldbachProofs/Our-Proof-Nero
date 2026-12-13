import HistoryRecord
import HistoryNoPropagation
namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical
variable {α : Type} [LinearOrder α] [OrderBot α]
  {I X Y : Frame α} {src : X.coord → I.coord} {fold : Y.coord → X.coord}
  {side : I.coord → Option Bool}

variable {A B : Set (I.coord → ℚ)} {x y : I.coord → ℚ} {xi eta zeta : I.coord}
  {l r : X.coord → Y.coord}
  {left right : (X.coord → ℚ) → (Y.coord → ℚ)}
variable (c : Context I side A B x y xi eta zeta)
include c

theorem Invariant.weak (inv : Invariant I X src side xi y) (D : Twin l r)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure False ⊥)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (spec : Y.spectrum = left '' X.spectrum ∪ right '' X.spectrum)
    (gy : Good (full Y)) (safe : MixedPSafe Y (src ∘ D.fold) side xi y) :
    Invariant I Y (src ∘ D.fold) side xi y := by
  obtain ⟨edge,v⟩ := inv.graph
  obtain ⟨L,R,lf,ls,rf,rs⟩ := copy_embeddings D hl hr bl br (Or.inl spec)
  refine ⟨gy,inv.pureCond.next (pure_I D hl hr bl br (side ∘ src) T spec),?_,?_,?_,
    control_I inv.ctrl D hl hr bl br T spec,safe⟩
  · have sub : ∀ w ∈ Y.spectrum, w ∈ left '' X.spectrum ∨ w ∈ right '' X.spectrum ∨
        ∃ p, (False ∧ clique edge p) ∧ (w = left p + right p ∨ w = -(left p + right p)) := by
      rw [spec]
      exact fun _ h => Or.imp_right Or.inl h
    exact ⟨_,v.extend (Y := Y) hl hr bl br T D sub⟩
  · apply inv.loc.next inv.good gy D T hl hr bl br L R lf ls rf rs
    intro p j U d a b i k _ _ hd _ w hw
    rw [← spec]
    rcases hw with rfl|⟨u,hu,rfl⟩
    · exact hd
    · exact d.2.2.2.2.1 u hu
  · exact inv.origins.weak L R (by rwa [ls,rs])

theorem Invariant.strong (inv : Invariant I X src side xi y)
    {p : X.coord → ℚ} {j U} (d : Danger X p j U) (D : Twin l r)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True
      (rank Y.ht Y.pair (active (left '' U))))
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (ne : l j ≠ r j)
    (spec : Y.spectrum = (left '' X.spectrum ∪ right '' X.spectrum) ∪
      {left p + right p, -(left p + right p)})
    (gy : Good (full Y)) (safe : MixedPSafe Y (src ∘ D.fold) side xi y) :
    Invariant I Y (src ∘ D.fold) side xi y := by
  obtain ⟨edge,v⟩ := inv.graph
  obtain ⟨L,R,lf,ls,rf,rs⟩ := copy_embeddings D hl hr bl br (Or.inr ⟨p,j,ne,d.1,spec⟩)
  have ret := c.project inv.loc
  have pureMove := pure_step D hl hr bl br (side ∘ src) ret
    (Or.inr ⟨p,j,U,d,⟨Set.mem_univ _,ne⟩,T,spec⟩)
  refine ⟨gy,inv.pureCond.next pureMove,⟨_,valid_with_new v inv.good d D T hl hr bl br spec⟩,
    ?_,?_,control_II inv.ctrl D hl hr bl br T spec inv.pureCond.initial ret d
      (fun m => (inv.profiles c p j U d m).centre.unique),safe⟩
  · apply inv.loc.next inv.good gy D T hl hr bl br L R lf ls rf rs
    intro q k V d' u w a b hx hy hd mix
    exact old_tests_of_mixed c.g c.spec c.good c.cross c.seed inv.origins v inv.good
      d inv.loc D T hl hr bl br ne spec gy d' hx hy hd mix
  · apply inv.origins.strong (p := p) (j := j) (U := U) L R
    · rwa [lf,rf,ls]
    · rwa [lf,rf]
    · exact inv.loc.mixed v inv.good d
    · rw [ls,rs]
      exact mixed_fork D hl hr (side ∘ src) p
    · rwa [ls,rs]

#print axioms Invariant.weak
#print axioms Invariant.strong
end E949.History
