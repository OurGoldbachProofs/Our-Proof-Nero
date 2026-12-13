import HistoryAll

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

/-- R001 Lemma 3. The cross-layer extension preserves each old branch
    exactly, contains the prescribed sum, has countable syntax whenever
    the old branch does, and passes every finite replication history. -/
theorem lemma_three
    (cond : Condition Move Good (full X))
    (D : Twin l r)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure False ⊥)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (p : X.coord → ℚ) {xi zeta : Y.coord}
    (s : Seed Y.ht Y.pair Y.closure D.side (left p) (right p) xi zeta)
    (avoid : ∀ u ∈ dyHull (insert (left p) (offsets D.side (right '' X.spectrum) (right p))),
      ∀ v ∈ dyHull (insert (left p) (offsets D.side (right '' X.spectrum) (right p))),
      u-v ∉ left '' X.spectrum) :
    let S := initialSpectrum (left '' X.spectrum) (right '' X.spectrum) (left p) (right p) D.side
    let I := replaceSpectrum Y S
    Condition Move Good (full I) ∧
      (HasSyntax X → HasSyntax I) ∧
      left p + right p ∈ S ∧
      (∀ u, left u ∈ S ↔ u ∈ X.spectrum) ∧
      (∀ u, right u ∈ S ↔ u ∈ X.spectrum) := by
  obtain ⟨eta,c⟩ := history_context cond D T hl hr bl br p s avoid
  obtain ⟨ctrl,pureCond,syntaxH⟩ := history_start cond D T hl hr bl br p s
  obtain ⟨sum,_,ls,rs,_⟩ := initial_amalgam cond D T hl hr bl br p s avoid
  exact ⟨c.condition ctrl pureCond,syntaxH,sum,ls,rs⟩

#print axioms lemma_three
end E949.History
