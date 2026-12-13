import HistoryLocatedOld
import HistoryOrigin
namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical
variable {α : Type} [LinearOrder α] [OrderBot α]
  {I X Y : Frame α} {src : X.coord → I.coord} {fold : Y.coord → X.coord}
  {side : I.coord → Option Bool}

variable {l r : X.coord → Y.coord}
  {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

theorem Located.next (loc : Located I X src side)
    (gx : Good (full X)) (gy : Good (full Y))
    (D : Twin l r) {strong : Prop} {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure strong level)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (L R : Embedding X Y D.fold)
    (lf : L.f = l) (ls : L.send = left) (rf : R.f = r) (rs : R.send = right)
    (old : ∀ p j U, Danger Y p j U →
      ∀ x y a b, Mix p U x a → Mix p U y b → x-y ∈ Y.spectrum →
      (∃ w ∈ tests p U (x-y), Mixed (side ∘ (src ∘ D.fold)) w) →
      tests p U (x-y) ⊆ left '' X.spectrum ∪ right '' X.spectrum) :
    Located I Y (src ∘ D.fold) side := by
  intro p j U d x y a b hx hy hd mix
  have sub : left '' X.spectrum ∪ right '' X.spectrum ⊆ Y.spectrum := by
    rw [← ls,← rs]
    rintro _ (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)
    · exact (L.exactSpec _).mpr hv
    · exact (R.exactSpec _).mpr hv
  rcases old_danger gx gy D T hl hr bl br sub d hx hy (old p j U d x y a b hx hy hd mix) with h|h
  · rw [← lf,← ls] at h
    exact loc.old L h hx hy hd mix
  · rw [← rf,← rs] at h
    exact loc.old R h hx hy hd mix

#print axioms Located.next
end E949.History
