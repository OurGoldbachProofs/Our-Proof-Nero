import HistoryGeometry
import HistoryPair

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

theorem Twin.tests_side (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    (S : Set (X.coord → ℚ)) (W : Set (Y.coord → ℚ))
    (old : W ⊆ left '' S ∪ right '' S)
    (one : ∃ b, ∀ t ∈ W, OnSide D.side t b) :
    W ⊆ left '' S ∨ W ⊆ right '' S := by
  obtain ⟨b,hb⟩ := one
  cases b with
  | false =>
    left
    intro t ht
    rcases old ht with h|⟨v,hv,rfl⟩
    · exact h
    apply (D.agree hl hr S (right v) _).mpr ⟨v,hv,rfl⟩
    intro i hi
    by_contra ne
    have hs := hb _ ht i ne
    have h' : i ∈ Set.range r := by by_contra n; exact ne (hr.2 v i n)
    obtain ⟨j,rfl⟩ := h'
    have other := D.rs j
    unfold together at hs other
    grind
  | true =>
    right
    intro t ht
    rcases old ht with ⟨v,hv,rfl⟩|h
    · apply (D.agree hl hr S (left v) _).mp ⟨v,hv,rfl⟩
      intro i hi
      by_contra ne
      have hs := hb _ ht i ne
      have h' : i ∈ Set.range l := by by_contra n; exact ne (hl.2 v i n)
      obtain ⟨j,rfl⟩ := h'
      have other := D.ls j
      unfold together at hs other
      grind
    · exact h

def LiftedDanger (X Y : Frame α) (f : X.coord → Y.coord)
    (send : (X.coord → ℚ) → (Y.coord → ℚ))
    (p : Y.coord → ℚ) (j : Y.coord) (U : Set (Y.coord → ℚ)) :=
  ∃ i, f i = j ∧ send (pull f p) = p ∧ send '' (pull f '' U) = U ∧
    Danger X (pull f p) i (pull f '' U)

theorem pull_tests {f : X.coord → Y.coord}
    {send : (X.coord → ℚ) → (Y.coord → ℚ)}
    (good : Good (full X)) (hf : Relabels f send) (inj : Set.InjOn f Set.univ)
    (branch : Branch X Y Set.univ f)
    (sub : send '' X.spectrum ⊆ Y.spectrum)
    {p j U} (d : Danger Y p j U)
    {x y a b} (hx : Mix p U x a) (hy : Mix p U y b)
    (test : tests p U (x-y) ⊆ send '' X.spectrum) :
    LiftedDanger X Y f send p j U := by
  let T : State α := ⟨replaceSpectrum Y (send '' X.spectrum), f '' Set.univ⟩
  have e : Extension (full X) T f send :=
    ⟨rfl,fun _ _ h => inj (Set.mem_univ _) (Set.mem_univ _) h,
      hf,⟨branch.order,branch.comparison,branch.closure⟩,rfl,rfl⟩
  obtain ⟨marked,small,nonempty,finite,_,neg,dbl,_⟩ := d
  have dt : Danger T.data p j U :=
    ⟨marked,small,nonempty,finite,fun u hu => test (Or.inr ⟨u,hu,rfl⟩),
      fun h => neg (sub h),fun h => dbl (sub h),x,y,a,b,hx,hy,test (Or.inl rfl)⟩
  exact e.pull_danger good dt

end E949.History
