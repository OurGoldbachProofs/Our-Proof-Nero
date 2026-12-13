import HistoryMoveIff
import HistoryPureMove
import MarkerAPI

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}


theorem hit_of_root (bl : Branch X Y Set.univ l) {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True level)
    {p : X.coord → ℚ} {j : X.coord} (ne : l j ≠ r j) (marked : p j ≠ 0)
    (u : X.coord → ℚ) (fixed : ∀ i, l i ≠ r i → u i = 0) :
    Hit X p (p+u) j := by
  have same : ∀ i, (p+u) i ≠ p i → i ∈ root Set.univ l r := by
    intro i h
    refine ⟨Set.mem_univ _,?_⟩
    by_contra e
    exact h (by rw [Pi.add_apply,fixed i e,add_zero])
  refine ⟨marked,by rw [Pi.add_apply,fixed j ne,add_zero],?_⟩
  intro i k diff hi hk cover
  have kept := (bl.closure i (Set.mem_univ _) k (Set.mem_univ _) diff j (Set.mem_univ _)).mp cover
  exact (T.avoid i (same _ hi) k (same _ hk) diff j ⟨Set.mem_univ _,ne⟩).1 kept

theorem pure_no_marker (D : Twin l r)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    {kind : X.coord → Option Bool}
    (cond : Condition Move Good (full (pureFrame X kind))) (ret : PureReturn X kind)
    {p : X.coord → ℚ} {j : X.coord} {U : Set (X.coord → ℚ)}
    (danger : Danger X p j U) (ne : l j ≠ r j)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True
      (rank Y.ht Y.pair (active (left '' U))))
    (pure : ¬ Mixed kind p) :
    ∀ u, (∀ i, l i ≠ r i → u i = 0) → p+u ∈ X.spectrum → ¬ Mixed kind (p+u) →
      (p-u ∈ X.spectrum ∧ ¬ Mixed kind (p-u) ∨ highMarker X.ht X.pair p (p+u)) → False := by
  obtain ⟨V,dv,hv⟩ := ret p j U danger pure
  have table := lower_table (X := X) (Y := Y) (U := U) (V := V) hl bl T hv
  let Z := replaceSpectrum Y
    ((left '' (pureFrame X kind).spectrum ∪ right '' (pureFrame X kind).spectrum) ∪
      {left p + right p, -(left p + right p)})
  have bL : Branch (pureFrame X kind) Z Set.univ l := ⟨bl.order,bl.comparison,bl.closure⟩
  have bR : Branch (pureFrame X kind) Z Set.univ r := ⟨br.order,br.comparison,br.closure⟩
  have step : Move (full (pureFrame X kind)) (full Z) :=
    ⟨l,r,left,right,hl,hr,bL,bR,full_coverage D,
      Or.inr ⟨p,j,V,dv,⟨Set.mem_univ _,ne⟩,table,rfl⟩⟩
  have no := (move_II (X := pureFrame X kind) (Y := Z) cond.initial D table hl hr bL bR
    (p := p) ne danger.1 rfl).mp (cond.next step).initial
  intro u hu hx px obs
  exact no ⟨u,hu,⟨hx,px⟩,obs⟩

#print axioms hit_of_root
#print axioms pure_no_marker
end E949.History
