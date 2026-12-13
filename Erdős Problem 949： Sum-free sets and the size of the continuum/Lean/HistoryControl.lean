import HistoryPureMove
import MarkerAPI

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
  {src : X.coord → σ} {side : σ → Option Bool} {xi : σ}
  {l r : X.coord → Y.coord} {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

def Control (X : Frame α) (src : X.coord → σ) (side : σ → Option Bool) (xi : σ) : Prop :=
  ∃ edge : X.coord → X.coord → Prop,
    Valid (pureFrame X (side ∘ src)) edge src (admissibleSources side xi) ∧
    (∀ w ∈ X.spectrum, Mixed (side ∘ src) w → ∀ i k, SplitAt X src side w i k → ¬ edge i k) ∧
    (∀ w ∈ X.spectrum, Mixed (side ∘ src) w →
     ∀ z ∈ X.spectrum, Mixed (side ∘ src) z → ∀ i k,
      SplitAt X src side w i k → SplitAt X src side z i k →
      w i = z i ∨ ∀ j, side (src j) ≠ some true → w j ≠ 0 → z j ≠ 0 → w j = -z j)

theorem control_initial {side : X.coord → Option Bool} {xi : X.coord}
    {edge : X.coord → X.coord → Prop}
    (v : Valid (pureFrame X side) edge id (admissibleSources side xi)) :
    Control X id side xi :=
  ⟨edge,v,fun _ _ _ _ _ h => (h.1 h.2.1).elim,
   fun _ _ _ _ _ _ _ _ h _ => (h.1 h.2.1).elim⟩

theorem Control.out (c : Control X src side xi)
    (g : Good (full (pureFrame X (side ∘ src)))) (ret : PureReturn X (side ∘ src))
    {p j U} (d : Danger X p j U) (hp : ¬ Mixed (side ∘ src) p) : ForkControl X src side p := by
  obtain ⟨edge,v,sep,shared⟩ := c
  obtain ⟨V,dv,_⟩ := ret p j U d hp
  refine ⟨?_,?_,shared⟩
  · intro w hw m i k h z hz n
    by_contra! bad
    exact sep w hw m i k h (v.2 z ⟨hz,n⟩ i k bad.1 bad.2)
  · intro w hw m i k h
    by_contra! bad
    exact sep w hw m i k h (v.danger g dv i k bad.1 bad.2)

def Inherited (X Y : Frame α) (fold : Y.coord → X.coord) (src : X.coord → σ)
    (side : σ → Option Bool) (w : Y.coord → ℚ) (i k : Y.coord) : Prop :=
  ∃ x ∈ X.spectrum, Mixed (side ∘ src) x ∧ SplitAt X src side x (fold i) (fold k) ∧
    ∀ a, w a ≠ 0 → w a = x (fold a)

theorem Control.update (c : Control X src side xi)
    (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    {strong : Prop} {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure strong level)
    (pureSpec : ∀ e, Valid (pureFrame X (side ∘ src)) e src (admissibleSources side xi) →
      ∀ w ∈ (pureFrame Y (side ∘ (src ∘ D.fold))).spectrum,
        w ∈ left '' (pureFrame X (side ∘ src)).spectrum ∨
        w ∈ right '' (pureFrame X (side ∘ src)).spectrum ∨
        ∃ p, (strong ∧ clique e p) ∧ (w = left p + right p ∨ w = -(left p + right p)))
    (t : Y.coord → ℚ)
    (classify : ∀ w ∈ Y.spectrum, Mixed (side ∘ (src ∘ D.fold)) w → ∀ i k,
      SplitAt Y (src ∘ D.fold) side w i k →
      (together (D.side i) (D.side k) ∧ Inherited X Y D.fold src side w i k) ∨
      (¬ strong ∧ ¬ together (D.side i) (D.side k) ∧ (w = t ∨ w = -t))) :
    Control Y (src ∘ D.fold) side xi := by
  obtain ⟨e,v,sep,shared⟩ := c
  have b1 : Branch (pureFrame X (side ∘ src)) (pureFrame Y (side ∘ (src ∘ D.fold))) Set.univ l :=
    ⟨bl.order,bl.comparison,bl.closure⟩
  have b2 : Branch (pureFrame X (side ∘ src)) (pureFrame Y (side ∘ (src ∘ D.fold))) Set.univ r :=
    ⟨br.order,br.comparison,br.closure⟩
  refine ⟨_,v.extend (Y := pureFrame Y (side ∘ (src ∘ D.fold))) hl hr b1 b2 T D (pureSpec e v),?_,?_⟩
  · intro w hw m i k h adj
    rcases classify w hw m i k h with ⟨_,x,hx,mx,s,_⟩ | ⟨ns,nt,_⟩
    · exact sep x hx mx _ _ s adj.1
    · exact nt (adj.2.resolve_left ns)
  · intro w hw m z hz n i k h h'
    rcases classify w hw m i k h with ⟨a,x,hx,mx,s,f⟩ | ⟨_,a,sw⟩
    · obtain ⟨_,y,hy,my,s',g⟩ := (classify z hz n i k h').resolve_right (fun r => r.2.1 a)
      rcases shared x hx mx y hy my _ _ s s' with eq|opp
      · left
        rw [f i h.2.2.2.1,g i h'.2.2.2.1,eq]
      · right
        intro j hj wj zj
        have fw := f j wj
        have gz := g j zj
        rw [fw,gz]
        exact opp _ hj (fun he => wj (fw.trans he)) (fun he => zj (gz.trans he))
    · obtain ⟨_,_,sz⟩ := (classify z hz n i k h').resolve_left (fun r => a r.1)
      rcases sw with rfl|rfl <;> rcases sz with rfl|rfl <;> simp

#print axioms Control.update
end E949.History
