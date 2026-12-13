import HistorySecond
import HistoryStrong

namespace E949.External
open E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {ι α I : Type} [LinearOrder α] [OrderBot α]
    {K : Data ι α} {P : I → Piece ι} {J : Set ι} {δ : α}

theorem tall_pair (strong : Strong K)
    (small : ∀ i j, i ≠ j → (K.closure i j).Countable)
    (fin : J.Finite) (delta : ∀ i j, i ≠ j → (P i).coords ∩ (P j).coords = J)
    (bound : ∀ i, ∀ k ∈ (P i).coords, K.ht k ≤ δ)
    (leaf : ∀ i, ((P i).coords \ J).Nonempty)
    (W : Set I) (big : ¬ W.Countable) :
    ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Clear K (P i) (P j) ∧ Tall K (P i) (P j) := by
  have remain : ¬ (W \ dirty K J P).Countable := by
    intro h
    apply big
    apply (h.union (countable_dirty fin small delta)).mono
    intro i hi
    by_cases bad : i ∈ dirty K J P
    · exact Or.inr bad
    · exact Or.inl ⟨hi,bad⟩
  let A := fun i => (P i).coords \ J
  have dis : ∀ i ∈ W \ dirty K J P, ∀ j ∈ W \ dirty K J P, i ≠ j → Disjoint (A i) (A j) := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hx.2 (by rw [← delta i j ne]; exact ⟨hx.1,hy.1⟩)
  obtain ⟨i,hi,j,hj,ne,ranks⟩ := strong _ remain A
    (fun i _ => (P i).finite.subset Set.sdiff_subset) (fun i _ => leaf i) dis δ
  refine ⟨i,hi.1,j,hj.1,ne,clear_of_clean delta ne hi.2 hj.2,?_⟩
  intro a ha b hb k hk
  have a' : a ∉ J := by rw [← delta i j ne]; exact fun h => ha.2 h.2
  have b' : b ∉ J := by rw [← delta i j ne]; exact fun h => hb.2 h.1
  have h := ranks a ⟨ha.1,a'⟩ b ⟨hb.1,b'⟩
  exact le_trans (hk.elim (bound i k) (bound j k)) h

theorem aligned_pair (strong : Strong K)
    (small : ∀ i j, i ≠ j → (K.closure i j).Countable)
    (large : ¬ Countable I) (valid : ∀ i, Valid K (P i))
    (fin : J.Finite) (delta : ∀ i j, i ≠ j → (P i).coords ∩ (P j).coords = J)
    (count : (Set.Iic δ).Countable) (bound : ∀ i, ∀ k ∈ (P i).coords, K.ht k ≤ δ)
    (leaf : ∀ i, ((P i).coords \ J).Nonempty)
    (x : I → ι → ℚ) :
    ∃ i j, i ≠ j ∧ Clear K (P i) (P j) ∧ Tall K (P i) (P j) ∧
      ∃ f send, Mirror K (P i) (P j) f send ∧
        (∀ a : ↥(P i).coords, K.ht a.val = K.ht (f a).val) ∧
        send (pull Subtype.val (x i)) = pull Subtype.val (x j) := by
  letI : Fintype ↥J := fin.fintype
  haveI : Countable ↥(Set.Iic δ) := count.to_subtype
  let mark := fun i (a : ↥(P i).coords) =>
    some (rootMark J (P i) a,(⟨K.ht a.val,bound i _ a.property⟩ : ↥(Set.Iic δ)),x i a.val)
  obtain ⟨W,big,iso⟩ := thin_root large (fun i => frame K (P i)) mark
    (fun i => (valid i).2.1)
  obtain ⟨i,hi,j,hj,ne,clear,tall⟩ := tall_pair strong small fin delta bound leaf W big
  obtain ⟨f,send,e,he⟩ := iso i hi j hj
  have coords : ∀ a : ↥(P i).coords, rootMark J (P j) (f a) = rootMark J (P i) a ∧
      K.ht (f a).val = K.ht a.val ∧ x j (f a).val = x i a.val := by
    intro a
    have eq := Option.some.inj (he a)
    exact ⟨congrArg Prod.fst eq,
      congrArg (fun t : Option ↥J × ↥(Set.Iic δ) × ℚ => t.2.1.val) eq,
      congrArg (fun t : Option ↥J × ↥(Set.Iic δ) × ℚ => t.2.2) eq⟩
  have m : Mirror K (P i) (P j) f send :=
    ⟨e,fixed_of_mark (delta i j ne) (fun a => (coords a).1)⟩
  refine ⟨i,j,ne,clear,tall,f,send,m,fun a => (coords a).2.1.symm,?_⟩
  funext b
  obtain ⟨a,rfl⟩ := m.onto b
  exact (e.labels.1 (pull Subtype.val (x i)) a).trans (coords a).2.2.symm

#print axioms aligned_pair
end E949.External
