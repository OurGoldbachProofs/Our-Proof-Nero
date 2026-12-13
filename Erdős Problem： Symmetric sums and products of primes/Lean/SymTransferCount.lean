import Mathlib

namespace SymTransfer
open scoped Classical
open Finset

private theorem bad_card (s : Finset ℕ) (bad : Finset ℤ) (f : ℕ → ℤ)
    (inj : Function.Injective f) :
    (s.filter (fun n : ℕ => f n ∈ bad)).card ≤ bad.card := by
  rw [← card_image_of_injective _ inj]
  apply card_le_card
  intro z hz
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
  exact (mem_filter.mp hn).2

/-- Four injective maps exclude at most four copies of the exceptional set. -/
theorem select_d (G Bad : Set ℤ) (Forbidden : Set ℕ) (y : ℤ) (hr : 100 ≤ y.natAbs)
    (hc : ((Icc (-(3 * (y.natAbs : ℤ))) (3 * (y.natAbs : ℤ))).filter
      (fun z => z ∉ G ∨ z ∈ Bad)).card ≤ y.natAbs / 40)
    (hf : ((Icc 1 y.natAbs).filter (fun n => n ∈ Forbidden)).card ≤ y.natAbs / 100) :
    ∃ d : ℕ, y.natAbs / 10 ≤ d ∧ d ≤ y.natAbs / 4 ∧ d ∉ Forbidden ∧
      (y - d ∈ G ∧ y - d ∉ Bad) ∧ (y + d ∈ G ∧ y + d ∉ Bad) ∧
      (2*(y-d) ∈ G ∧ 2*(y-d) ∉ Bad) ∧ (2*(y+d) ∈ G ∧ 2*(y+d) ∉ Bad) := by
  let s := Icc (y.natAbs / 10) (y.natAbs / 4)
  let bad := (Icc (-(3 * (y.natAbs : ℤ))) (3 * (y.natAbs : ℤ))).filter
      (fun z => z ∉ G ∨ z ∈ Bad)
  let F := (Icc 1 y.natAbs).filter (fun n => n ∈ Forbidden)
  let A := s.filter (fun n : ℕ => y - n ∈ bad)
  let B := s.filter (fun n : ℕ => y + n ∈ bad)
  let C := s.filter (fun n : ℕ => 2 * (y - n) ∈ bad)
  let D := s.filter (fun n : ℕ => 2 * (y + n) ∈ bad)
  have small : (F ∪ (A ∪ (B ∪ (C ∪ D)))).card < s.card := by
    have ha : A.card ≤ bad.card := bad_card s bad (fun n => y - n) (by intro a b e; dsimp at e; omega)
    have hb : B.card ≤ bad.card := bad_card s bad (fun n => y + n) (by intro a b e; dsimp at e; omega)
    have hC : C.card ≤ bad.card := bad_card s bad (fun n => 2 * (y - n)) (by intro a b e; dsimp at e; omega)
    have hd : D.card ≤ bad.card := bad_card s bad (fun n => 2 * (y + n)) (by intro a b e; dsimp at e; omega)
    change bad.card ≤ _ at hc
    change F.card ≤ _ at hf
    have hs : s.card = y.natAbs / 4 + 1 - y.natAbs / 10 := Nat.card_Icc _ _
    have := card_union_le C D
    have h₁ := card_union_le B (C ∪ D)
    have h₂ := card_union_le A (B ∪ (C ∪ D))
    have h₃ := card_union_le F (A ∪ (B ∪ (C ∪ D)))
    omega
  obtain ⟨d,hs,hd⟩ := exists_mem_notMem_of_card_lt_card small
  have ds := mem_Icc.mp hs
  have good (z : ℤ) (inside : -(3 * (y.natAbs : ℤ)) ≤ z ∧ z ≤ 3 * (y.natAbs : ℤ))
      (outside : z ∉ bad) : z ∈ G ∧ z ∉ Bad := by
    have hh : ¬ (z ∉ G ∨ z ∈ Bad) := fun h => outside (mem_filter.mpr ⟨mem_Icc.mpr inside,h⟩)
    tauto
  simp only [mem_union,not_or] at hd
  exact ⟨d,ds.1,ds.2,fun h => hd.1 (mem_filter.mpr ⟨mem_Icc.mpr (by omega),h⟩),
    good _ (by omega) (fun h => hd.2.1 (mem_filter.mpr ⟨hs,h⟩)),
    good _ (by omega) (fun h => hd.2.2.1 (mem_filter.mpr ⟨hs,h⟩)),
    good _ (by omega) (fun h => hd.2.2.2.1 (mem_filter.mpr ⟨hs,h⟩)),
    good _ (by omega) (fun h => hd.2.2.2.2 (mem_filter.mpr ⟨hs,h⟩))⟩

#print axioms select_d

set_option maxHeartbeats 800000 in
theorem combine_bad (G Bad : Set ℤ) (r : ℕ) (hz : 0 ∉ Bad)
    (hb : ((Icc 1 (3*r)).filter (fun n : ℕ => (n:ℤ) ∈ Bad ∨ -(n:ℤ) ∈ Bad)).card ≤ 3*r/1000)
    (hg : ((Icc (-(3 * (r : ℤ))) (3 * (r : ℤ))).filter (fun z => z ∉ G)).card ≤ r/60) :
    ((Icc (-(3 * (r : ℤ))) (3 * (r : ℤ))).filter (fun z => z ∉ G ∨ z ∈ Bad)).card ≤ r/40 := by
  let s := (Icc 1 (3*r)).filter (fun n : ℕ => (n:ℤ) ∈ Bad ∨ -(n:ℤ) ∈ Bad)
  let t := (Icc (-(3 * (r : ℤ))) (3 * (r : ℤ))).filter (fun z => z ∉ G)
  refine le_trans (b := (t ∪ (s.image (fun n : ℕ => (n:ℤ)) ∪ s.image (fun n : ℕ => -(n:ℤ)))).card)
    (card_le_card ?_) ?_
  · intro z h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    rcases h₂ with hn|hbad
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h₁,hn⟩))
    have ne : z ≠ 0 := by rintro rfl; exact hz hbad
    have bounds := mem_Icc.mp h₁
    apply mem_union.mpr
    right
    apply mem_union.mpr
    by_cases hpos : 0 < z
    · left
      have eq : (z.natAbs : ℤ) = z := by omega
      refine mem_image.mpr ⟨z.natAbs,?_,eq⟩
      apply mem_filter.mpr
      exact ⟨mem_Icc.mpr (by omega),
        Or.inl (by rw [eq]; exact hbad)⟩
    · right
      have eq : -(z.natAbs : ℤ) = z := by omega
      refine mem_image.mpr ⟨z.natAbs,?_,eq⟩
      apply mem_filter.mpr
      exact ⟨mem_Icc.mpr (by omega),
        Or.inr (by rw [eq]; exact hbad)⟩
  · change s.card ≤ _ at hb
    change t.card ≤ _ at hg
    exact (card_union_le _ _).trans (Nat.add_le_add hg
      ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hb)
        (card_image_le.trans hb))) |>.trans (by omega))

#print axioms combine_bad
end SymTransfer
