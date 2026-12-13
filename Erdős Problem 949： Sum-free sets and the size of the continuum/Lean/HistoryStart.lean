import HistoryControl
import HistoryInitialCode
import HistoryPureReturn

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

theorem history_start
    (cond : Condition Move Good (full X))
    (D : Twin l r)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure False ⊥)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (p : X.coord → ℚ) {xi zeta : Y.coord}
    (s : Seed Y.ht Y.pair Y.closure D.side (left p) (right p) xi zeta) :
    let I := replaceSpectrum Y
      (initialSpectrum (left '' X.spectrum) (right '' X.spectrum) (left p) (right p) D.side)
    Control I id D.side xi ∧ Condition Move Good (full (pureFrame I D.side)) ∧
      (HasSyntax X → HasSyntax I) := by
  intro I
  obtain ⟨eta,g⟩ := seed_geometry cond D T hl hr br p s
  have e : (pureFrame I D.side).spectrum = left '' X.spectrum ∪ right '' X.spectrum :=
    pure_initial_eq (I := I) g rfl (D.agree hl hr X.spectrum)
  refine ⟨control_initial (X := I) (edge := fun a b => together (D.side a) (D.side b)) ?_,
    ?_,fun syn => initial_syntax (X := X) (Y := Y) syn hl hr D.side (left p) (right p)⟩
  · exact valid_pure_initial (X := X) (Y := pureFrame I D.side) D T xi s.pair hl hr e
  · have eq : pureFrame I D.side = replaceSpectrum Y (left '' X.spectrum ∪ right '' X.spectrum) :=
      pure_initial_frame (I := I) g rfl (D.agree hl hr X.spectrum)
    rw [eq]
    exact initial_pure_condition cond D T hl hr bl br

#print axioms history_start
end E949.History
