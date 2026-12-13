import MarkerH
import MarkerPureP
import HistoryMoveIffPure
import PairProfile

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}
    {src : X.coord → σ} {side : σ → Option Bool} {ξ : σ} {x y : σ → ℚ}
    {p : X.coord → ℚ} {j : X.coord} {U : Set (X.coord → ℚ)}

/-- Exclude both obstructions for a concrete operation II. Pure markers
descend to the pure condition. Mixed endpoints use the shape theorems;
only P for a mixed centre invokes the pair-history invariant. -/
theorem marker_close
    (gx : Good (full X)) (D : Twin l r)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True
      (rank Y.ht Y.pair (active (left '' U))))
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (ne : l j ≠ r j) (danger : Danger X p j U)
    (spec : Y.spectrum = (left '' X.spectrum ∪ right '' X.spectrum) ∪
      {left p + right p, -(left p + right p)})
    (cond : Condition Move Good (full (pureFrame X (side ∘ src))))
    (ret : PureReturn X (side ∘ src))
    (shapes : ∀ v ∈ X.spectrum, Mixed (side ∘ src) v → Shape X src side ξ x y v)
    (profiles : ∀ q i V, Danger X q i V → Mixed (side ∘ src) q → PairProfile X src side ξ y q i)
    (safe : MixedPSafe X src side ξ y)
    (fork : ¬ Mixed (side ∘ src) p → ForkControl X src side p) :
    Good (full Y) := by
  apply (move_II gx D T hl hr bl br ne danger.1 spec).mpr
  rintro ⟨u,fixed,hw,obstruction⟩
  have hit := hit_of_root bl T ne danger.1 u fixed
  rcases obstruction with hz|high
  · have eq : (p+u)+(p-u)=p+p := by abel
    by_cases mp : Mixed (side ∘ src) p
    · exact safe p j U danger (profiles p j U danger mp) danger.2.2.2.2.2.1
        danger.1 _ hw _ hz eq hit.2.1 (by rw [Pi.sub_apply,fixed j ne,sub_zero])
    by_cases m : Mixed (side ∘ src) (p+u) ∨ Mixed (side ∘ src) (p-u)
    · exact pure_pair (fork mp) shapes hw hz mp m hit eq
    · exact pure_no_marker D hl hr bl br cond ret danger ne T mp u fixed hw
        (fun h => m (Or.inl h)) (Or.inl ⟨hz,fun h => m (Or.inr h)⟩)
  · by_cases m : Mixed (side ∘ src) p ∨ Mixed (side ∘ src) (p+u)
    · exact marker_H hit (fun h => (profiles p j U danger h).centre) (shapes _ hw) m high
    · exact pure_no_marker D hl hr bl br cond ret danger ne T
        (fun h => m (Or.inl h)) u fixed hw (fun h => m (Or.inr h)) (Or.inr high)

#print axioms marker_close
end E949.History

