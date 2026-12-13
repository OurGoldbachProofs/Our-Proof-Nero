import HistoryBranches
import HistorySeed
import HistoryFull

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

theorem initial_pure_condition
    (cond : Condition Move Good (full X))
    (D : Twin l r)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure False ⊥)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r) :
    Condition Move Good (full (replaceSpectrum Y (left '' X.spectrum ∪ right '' X.spectrum))) := by
  apply cond.next
  refine ⟨l,r,left,right,hl,hr,⟨bl.order,bl.comparison,bl.closure⟩,
    ⟨br.order,br.comparison,br.closure⟩,?_,Or.inl ⟨T,rfl⟩⟩
  change (Set.univ : Set Y.coord) = l '' Set.univ ∪ r '' Set.univ
  rw [Set.image_univ,Set.image_univ]
  ext a
  constructor
  · intro _
    rcases D.cover a with e|e
    · exact Or.inl ⟨_,e⟩
    · exact Or.inr ⟨_,e⟩
  · exact fun _ => Set.mem_univ _

/-- The initial spectrum and its two inherited restrictions in the real
    copy data of a full state. In particular, agreement on the common root
    and midpoint closure of each image are consequences, not assumptions. -/
theorem initial_amalgam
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
    let spectrum := initialSpectrum (left '' X.spectrum) (right '' X.spectrum) (left p) (right p) D.side
    left p + right p ∈ spectrum ∧
      Good (full (replaceSpectrum Y spectrum)) ∧
      (∀ u, left u ∈ spectrum ↔ u ∈ X.spectrum) ∧
      (∀ u, right u ∈ spectrum ↔ u ∈ X.spectrum) ∧
      Valid (replaceSpectrum Y spectrum) (fun _ _ => True) id (admissibleSources D.side xi) := by
  have la : ∀ a ∈ left '' X.spectrum, ∀ i, D.side i = some true → a i = 0 := by
    rintro _ ⟨x,_,rfl⟩
    exact D.left_zero hl x
  have rb : ∀ b ∈ right '' X.spectrum, ∀ i, D.side i = some false → b i = 0 := by
    rintro _ ⟨x,_,rfl⟩
    exact D.right_zero hr x
  have cross : ∀ a, D.side a = some false → ∀ b, D.side b = some true →
      ∀ k, D.side k = none → Y.ht k ≤ rank Y.ht Y.pair {a,b} :=
    fun a ha b hb k hk => ordered_cross D T a b k ha hb (Or.inr hk)
  obtain ⟨sa,fa,ma⟩ := branch_good (Y := Y) cond.initial hl T.left bl
  obtain ⟨sb,fb,mb⟩ := branch_good (Y := Y) cond.initial hr T.right br
  obtain ⟨sum,sym,free,midpoint,ls,rs⟩ :=
    initial_good Y.ht Y.pair D.side la rb (D.agree hl hr X.spectrum) cross
      ma mb fa fb sa sb (D.left_zero hl p) (D.right_zero hr p)
      s.left s.useLeft s.lowRoot s.highRight s.pair avoid
  refine ⟨sum,⟨sym,free,midpoint⟩,?_,?_,?_,fun _ _ _ _ _ _ => trivial⟩
  · intro u
    exact (ls _ (D.left_zero hl u)).trans ⟨fun ⟨v,hv,e⟩ => (hl.injective e) ▸ hv,fun h => ⟨u,h,rfl⟩⟩
  · intro u
    exact (rs _ (D.right_zero hr u)).trans ⟨fun ⟨v,hv,e⟩ => (hr.injective e) ▸ hv,fun h => ⟨u,h,rfl⟩⟩
  · exact (valid_mixed_initial D T xi s.pair).1

#print axioms initial_pure_condition
#print axioms initial_amalgam
end E949.History

