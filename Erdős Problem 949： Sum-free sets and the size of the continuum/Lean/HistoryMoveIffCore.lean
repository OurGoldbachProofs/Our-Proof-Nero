import HistoryPrivate
import InitialGood

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}


theorem move_old (gx : Good (full X)) (D : Twin l r) {strong : Prop} {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure strong level)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r) :
    (∀ v ∈ (left '' X.spectrum ∪ right '' X.spectrum), -v ∈ (left '' X.spectrum ∪ right '' X.spectrum)) ∧
    Free (left '' X.spectrum ∪ right '' X.spectrum) ∧
    MidRule Y.ht Y.pair (left '' X.spectrum ∪ right '' X.spectrum) := by
  obtain ⟨sa,fa,ma⟩ := branch_good (Y := Y) gx hl T.left bl
  obtain ⟨sb,fb,mb⟩ := branch_good (Y := Y) gx hr T.right br
  have la : ∀ a ∈ left '' X.spectrum, ∀ i, D.side i = some true → a i = 0 := by
    rintro _ ⟨x,_,rfl⟩
    exact D.left_zero hl x
  have rb : ∀ b ∈ right '' X.spectrum, ∀ i, D.side i = some false → b i = 0 := by
    rintro _ ⟨x,_,rfl⟩
    exact D.right_zero hr x
  have root := D.agree hl hr X.spectrum
  refine ⟨?_,pure_free D.side la rb root fa fb,?_⟩
  · rintro v (h|h)
    · exact Or.inl (sa v h)
    · exact Or.inr (sb v h)
  · apply (midRule_pairClosure Y.ht Y.pair _).mp
    refine pure_mid _ _ D.side la rb root ?_
      ((midRule_pairClosure _ _ _).mpr ma) ((midRule_pairClosure _ _ _).mpr mb)
    exact fun a ha b hb k hk => ordered_cross D T a b k ha hb (Or.inr hk)

theorem move_I (gx : Good (full X)) (D : Twin l r)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure False ⊥)
    (hl : Relabels l left) (hr : Relabels r right)
    (bl : Branch X Y Set.univ l) (br : Branch X Y Set.univ r)
    (spec : Y.spectrum = left '' X.spectrum ∪ right '' X.spectrum) : Good (full Y) := by
  change (∀ v ∈ Y.spectrum, -v ∈ Y.spectrum) ∧ Free Y.spectrum ∧ MidRule Y.ht Y.pair Y.spectrum
  rw [spec]
  exact move_old gx D T hl hr bl br

variable {ι ν : Type} [Fintype ν] {a b : ι → ν} {L R : (ι → ℚ) → (ν → ℚ)}

theorem private_zero (D : Twin a b) (hl : Relabels a L) (hr : Relabels b R)
    (x : ι → ℚ) {i : ι} (ne : a i ≠ b i) : L x (b i) = 0 ∧ R x (a i) = 0 :=
  ⟨D.left_zero hl x _ (D.separated ne).2, D.right_zero hr x _ (D.separated ne).1⟩

theorem root_same (hl : Relabels a L) (hr : Relabels b R)
    {u : ι → ℚ} (hu : ∀ i, a i ≠ b i → u i = 0) : L u = R u := by
  apply same_on_root (D := Set.univ) hl hr
  intro i hi
  exact hu i (fun eq => hi ⟨Set.mem_univ _,eq⟩)

theorem move_pair (D : Twin a b) (hl : Relabels a L) (hr : Relabels b R)
    {S : Set (ι → ℚ)} {p : ι → ℚ} {j : ι}
    (ne : a j ≠ b j) (marked : p j ≠ 0) :
    (∃ x ∈ L '' S ∪ R '' S, ∃ y ∈ L '' S ∪ R '' S, x+y=L p+R p) ↔
    ∃ u, (∀ i, a i ≠ b i → u i = 0) ∧ p+u ∈ S ∧ p-u ∈ S := by
  have mixed : ∀ x ∈ S, ∀ y ∈ S, L x + R y = L p + R p →
      ∃ u, (∀ i, a i ≠ b i → u i = 0) ∧ p+u ∈ S ∧ p-u ∈ S := by
    intro x hx y hy he
    have root : ∀ i, a i ≠ b i → (x-p) i = 0 := by
      intro i hi
      have eq := congrFun he (a i)
      rw [Pi.add_apply, Pi.add_apply, hl.1, hl.1, (private_zero D hl hr y hi).2,
        (private_zero D hl hr p hi).2,add_zero,add_zero] at eq
      exact sub_eq_zero.mpr eq
    have balance : p-(x-p) = y := by
      apply hr.injective
      have hu := root_same hl hr root
      have calcL : L (x-p) + L p = L x := by rw [← hl.add,sub_add_cancel]
      have calcR : R (p-(x-p)) + R (x-p) = R p := by rw [← hr.add,sub_add_cancel]
      rw [← calcL,hu] at he
      have fin : R (p-(x-p)) + R (x-p) + L p = R y + R (x-p) + L p := by
        rw [calcR,add_comm (R p),← he]; abel
      exact add_right_cancel (add_right_cancel fin)
    exact ⟨x-p,root,by rwa [show p+(x-p) = x by abel],by rwa [balance]⟩
  constructor
  · rintro ⟨_,(⟨x,hx,rfl⟩|⟨x,hx,rfl⟩),_,(⟨y,hy,rfl⟩|⟨y,hy,rfl⟩),he⟩
    · have eq := congrFun he (b j)
      rw [Pi.add_apply,(private_zero D hl hr x ne).1,(private_zero D hl hr y ne).1,
        zero_add,(twin_values D hl hr p j ne).2] at eq
      exact (marked eq.symm).elim
    · exact mixed x hx y hy he
    · exact mixed y hy x hx ((add_comm _ _).trans he)
    · have eq := congrFun he (a j)
      rw [Pi.add_apply,(private_zero D hl hr x ne).2,(private_zero D hl hr y ne).2,
        zero_add,(twin_values D hl hr p j ne).1] at eq
      exact (marked eq.symm).elim
  · rintro ⟨u,hu,hx,hy⟩
    refine ⟨_,Or.inl ⟨_,hx,rfl⟩,_,Or.inr ⟨_,hy,rfl⟩,?_⟩
    rw [hl.add,root_same hl hr hu,add_assoc,← hr.add,show u+(p-u) = p by abel]

theorem move_free (D : Twin a b) (hl : Relabels a L) (hr : Relabels b R)
    {S : Set (ι → ℚ)} {p : ι → ℚ} {j : ι}
    (ne : a j ≠ b j) (marked : p j ≠ 0)
    (free : Free (L '' S ∪ R '' S))
    (sym : ∀ v ∈ L '' S ∪ R '' S, -v ∈ L '' S ∪ R '' S) :
    Free ((L '' S ∪ R '' S) ∪ {L p + R p, -(L p + R p)}) ↔
    ¬ ∃ u, (∀ i, a i ≠ b i → u i = 0) ∧ p+u ∈ S ∧ p-u ∈ S := by
  rw [← move_pair D hl hr ne marked]
  have v := twin_values D hl hr p j ne
  apply insert_pair free sym
  · intro e
    exact marked (v.1.symm.trans (congrFun e (a j)))
  · intro e
    have eq := congrFun e (a j)
    rw [Pi.add_apply,Pi.neg_apply,v.1] at eq
    exact marked (by linarith)
  · intro h
    apply ne
    refine old_single D hl hr h j ?_ ?_
    · rw [Pi.add_apply,v.1]
      intro e
      exact marked (by linarith)
    · rw [Pi.add_apply,v.2]
      intro e
      exact marked (by linarith)

#print axioms move_I
#print axioms move_free
end E949.History

