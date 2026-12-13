import HistoryStart

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α]

structure Context (I : Frame α) (side : I.coord → Option Bool)
    (A B : Set (I.coord → ℚ)) (x y : I.coord → ℚ) (xi eta zeta : I.coord) : Prop where
  g : InitialGeometry I.ht I.pair side A B x y xi eta
  spec : I.spectrum = initialSpectrum A B x y side
  good : Good (full I)
  agree : ∀ u : I.coord → ℚ, (∀ i, side i ≠ none → u i = 0) → (u ∈ A ↔ u ∈ B)
  cross : ∀ i, side i = some false → ∀ j, side j = some true → ∀ r, side r = none →
    I.ht r ≤ rank I.ht I.pair {i,j}
  seed : Seed I.ht I.pair I.closure side x y xi zeta

variable {X Y : Frame α} {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

theorem history_context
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
    let I := replaceSpectrum Y
      (initialSpectrum (left '' X.spectrum) (right '' X.spectrum) (left p) (right p) D.side)
    ∃ eta, Context I D.side (left '' X.spectrum) (right '' X.spectrum)
      (left p) (right p) xi eta zeta := by
  intro I
  obtain ⟨eta,g⟩ := seed_geometry cond D T hl hr br p s
  exact ⟨eta,g,rfl,(initial_amalgam cond D T hl hr bl br p s avoid).2.1,
    D.agree hl hr X.spectrum,
    fun i hi j hj k hk => ordered_cross D T i j k hi hj (Or.inr hk),s⟩

theorem Context.project {I : Frame α} {side : I.coord → Option Bool}
    {A B : Set (I.coord → ℚ)} {x y : I.coord → ℚ} {xi eta zeta : I.coord}
    {src : X.coord → I.coord} (c : Context I side A B x y xi eta zeta)
    (loc : Located I X src side) : PureReturn X (side ∘ src) :=
  located_return c.g c.spec c.good c.agree loc

#print axioms history_context
#print axioms Context.project
end E949.History
