import Mathlib

namespace Gaps.Fixed

theorem select_window {K k : ℕ} (S : Finset (Fin K)) (b : Fin K → ℕ) (hb : Monotone b)
    {a c : ℕ} (hac : a < c) (ha : k ≤ (S.filter (fun i => b i = a)).card)
    (hc : k ≤ (S.filter (fun i => b i = c)).card) (p : Fin k) :
    ∃ f : Fin (k+1) → Fin K, StrictMono f ∧ (∀ i, f i ∈ S) ∧
      (∀ i : Fin k, ∀ x ∈ S, f i.castSucc < x → x < f i.succ → False) ∧
      (∀ i, i.val ≤ p.val → b (f i) = a) ∧ (∀ i, p.val < i.val → a < b (f i)) := by
  classical
  let e : Fin S.card ≃o ↥S := S.orderIsoOfFin rfl
  have prefixCount (t : ℕ) (i : Fin S.card) :
      b (e i).val ≤ t ↔ i.val < (S.filter (fun j => b j ≤ t)).card := by
    constructor
    · intro h
      have bound : (Finset.Iic i).card ≤ (S.filter (fun j => b j ≤ t)).card :=
        Finset.card_le_card_of_injOn (fun j => (e j).val)
          (fun j hj => Finset.mem_filter.mpr ⟨(e j).property,
            (hb (show (e j).val ≤ (e i).val from e.monotone (Finset.mem_Iic.mp hj))).trans h⟩)
          (fun _ _ _ _ eq => e.injective (Subtype.ext eq))
      rw [Fin.card_Iic] at bound
      exact bound
    · contrapose!
      intro h
      have bound : (S.filter (fun j => b j ≤ t)).card ≤ (Finset.Iio i).card := by
        let g (x : Fin K) : Fin S.card := if hx : x ∈ S then e.symm ⟨x,hx⟩ else i
        apply Finset.card_le_card_of_injOn g
        · intro x hx
          obtain ⟨hs,lt⟩ := Finset.mem_filter.mp hx
          apply Finset.mem_Iio.mpr
          simp only [g,dite_eq_left hs]
          apply e.lt_iff_lt.mp
          rw [e.apply_symm_apply]
          exact lt_of_not_ge fun ge => h.not_ge ((hb ge).trans lt)
        · intro x hx y hy eq
          simp only [g,dite_eq_left (Finset.mem_filter.mp hx).1,dite_eq_left (Finset.mem_filter.mp hy).1] at eq
          exact congrArg Subtype.val (e.symm.injective eq)
      simpa using bound
  let cut := (S.filter (fun j => b j ≤ a)).card
  have room : cut + k ≤ S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (fun j => b j ≤ a)
    unfold cut
    rw [← h]
    exact Nat.add_le_add_left (hc.trans (Finset.card_le_card (fun j hj => by
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hs,by omega⟩))) _
  have left : (S.filter (fun j => b j < a)).card + k ≤ cut := by
    let A := S.filter (fun j => b j < a)
    let B := S.filter (fun j => b j = a)
    have dis : Disjoint A B := Finset.disjoint_left.mpr fun j h g =>
      (Finset.mem_filter.mp h).2.ne (Finset.mem_filter.mp g).2
    apply le_trans (Nat.add_le_add_left ha _)
    rw [← Finset.card_union_of_disjoint dis]
    apply Finset.card_le_card
    intro j hj
    rcases Finset.mem_union.mp hj with h|h
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.le⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.le⟩
  let pos (i : Fin (k+1)) : Fin S.card := ⟨cut - (p.val+1) + i.val, by omega⟩
  refine ⟨fun i => (e (pos i)).val,?_,fun i => (e (pos i)).property,?_,?_,?_⟩
  · intro i j h
    exact e.strictMono (show pos i < pos j from Nat.add_lt_add_left h _)
  · intro i x hx h₁ h₂
    obtain ⟨j,hj⟩ := e.surjective ⟨x,hx⟩
    have l : pos i.castSucc < j := e.lt_iff_lt.mp (by rw [hj]; exact h₁)
    have r : j < pos i.succ := e.lt_iff_lt.mp (by rw [hj]; exact h₂)
    simp only [pos,Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at l r
    omega
  · intro i hi
    apply le_antisymm ((prefixCount a (pos i)).mpr (show (pos i).val < cut by simp only [pos]; omega))
    by_contra! h
    have h' := (prefixCount (a-1) (pos i)).mp (by omega)
    have sub := Finset.card_le_card (show (S.filter (fun j => b j ≤ a-1)) ⊆
        S.filter (fun j => b j < a) by
      intro j hj
      obtain ⟨hs,le⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hs,by omega⟩)
    simp only [pos] at h'
    omega
  · intro i hi
    exact lt_of_not_ge fun lt => by
      have l : (pos i).val < cut := (prefixCount a _).mp lt
      simp only [pos] at l
      omega

#print axioms select_window
end Gaps.Fixed
