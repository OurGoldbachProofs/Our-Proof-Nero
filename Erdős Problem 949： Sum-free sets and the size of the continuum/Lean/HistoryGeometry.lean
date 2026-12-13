import HistoryAmalgam
import InitialDanger

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

theorem seed_geometry
    (cond : Condition Move Good (full X))
    (D : Twin l r)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure False ⊥)
    (hl : Relabels l left) (hr : Relabels r right)
    (br : Branch X Y Set.univ r)
    (p : X.coord → ℚ) {xi zeta : Y.coord}
    (s : Seed Y.ht Y.pair Y.closure D.side (left p) (right p) xi zeta) :
    ∃ eta, InitialGeometry Y.ht Y.pair D.side (left '' X.spectrum) (right '' X.spectrum)
      (left p) (right p) xi eta := by
  obtain ⟨eta,he,ne,top⟩ := highest_right Y.ht D.side s.left s.highRight
  obtain ⟨sb,_,mb⟩ := branch_good (Y := Y) cond.initial hr T.right br
  refine ⟨eta,?_,?_,D.left_zero hl p,D.right_zero hr p,s.left,s.useLeft,he,ne,
    ?_,?_,s.lowRoot,s.pair,?_,sb⟩
  · rintro _ ⟨v,_,rfl⟩
    exact D.left_zero hl v
  · rintro _ ⟨v,_,rfl⟩
    exact D.right_zero hr v
  · intro i hi
    exact ((s.highRight i hi).trans_eq top).le
  · intro i hi
    rw [← top]
    exact Finset.le_sup (f := Y.ht) (mem_nz.mpr hi)
  · apply offsets_mid D.side (right '' X.spectrum) (right p) Y.ht Y.pair ne he _ mb
    exact lt_of_le_of_lt (rank_mono Y.ht Y.pair (offsets_subset D.side))
      (s.lowRoot.trans ((s.highRight xi (by simp [s.left])).trans_eq top))

#print axioms seed_geometry
end E949.History
