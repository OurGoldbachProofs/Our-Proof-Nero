import Mathlib

namespace Q484.Local

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Double counting the unused rows over all translates, paper line 924. -/
theorem translate_row_sum (S U : Finset G) :
    (∑ x : G, (S.filter fun a => x + a ∈ U).card) = S.card * U.card := by
  have h (a : G) : (∑ x : G, if x + a ∈ U then 1 else 0 : ℕ) = U.card := by
    calc
      _ = ∑ y : G, if y ∈ U then 1 else 0 :=
        Equiv.sum_comp (Equiv.addRight a) (fun y => if y ∈ U then (1 : ℕ) else 0)
      _ = U.card := by rw [← Finset.sum_filter]; simp
  calc
    _ = ∑ x : G, ∑ a ∈ S, if x + a ∈ U then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      simp
    _ = _ := by rw [Finset.sum_comm]; simp only [h, sum_const, smul_eq_mul]

theorem large_unused_translate (S U : Finset G) (d : ℕ)
    (hu : Fintype.card G ≤ U.card * d) :
    ∃ B : Finset G, B ⊆ U ∧ S.card ≤ B.card * d ∧ B.card ≤ S.card ∧
      ∃ x : G, ∀ y ∈ B, ∃ a ∈ S, x + a = y := by
  have hex : ∃ x : G, S.card ≤ (S.filter fun a => x + a ∈ U).card * d := by
    by_contra! hn
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (univ : Finset G).Nonempty)
      (fun x _ => hn x)
    rw [← Finset.sum_mul, translate_row_sum, sum_const, card_univ, smul_eq_mul,
      Nat.mul_assoc] at hlt
    apply (not_lt_of_ge _ hlt)
    rw [Nat.mul_comm (Fintype.card G)]
    exact Nat.mul_le_mul_left _ hu
  obtain ⟨x, hx⟩ := hex
  let T := S.filter fun a => x + a ∈ U
  have hc : (T.image (fun a => x + a)).card = T.card :=
    Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  refine ⟨T.image (fun a => x + a), ?_, by rw [hc]; exact hx,
    by rw [hc]; exact card_le_card (filter_subset _ _), x, ?_⟩
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp ha).2
  · intro y hy
    obtain ⟨a, ha, he⟩ := mem_image.mp hy
    exact ⟨a, (mem_filter.mp ha).1, he⟩

/-- Greedy partition at reciprocal density 1/d. Each retained block comes from
one translate, so any bound on its exceptional shifts passes to that block. -/
theorem greedy_translate_partition (S : Finset G) (hs : S.Nonempty) (d : ℕ)
    (U : Finset G) :
    ∃ (R : Finset G) (blocks : Finset (Finset G)),
      R ⊆ U ∧ R.card * d < Fintype.card G ∧
      (∀ y ∈ U, y ∈ R ∨ ∃ B ∈ blocks, y ∈ B) ∧
      (∀ B ∈ blocks, B ⊆ U ∧ Disjoint B R ∧ S.card ≤ B.card * d ∧
        B.card ≤ S.card ∧ ∃ x : G, ∀ y ∈ B, ∃ a ∈ S, x + a = y) ∧
      (∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C → Disjoint B C) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hu : U.card * d < Fintype.card G
    · exact ⟨U, ∅, Subset.rfl, hu, fun _ hy => Or.inl hy, by simp, by simp⟩
    obtain ⟨B, hb, hlo, hhi, hx⟩ := large_unused_translate S U d (le_of_not_gt hu)
    have hpos : 0 < B.card := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, Nat.zero_mul] at hlo
      exact (not_lt_of_ge hlo) (card_pos.mpr hs)
    have hsub : U \ B ⊆ U := sdiff_subset
    have hstrict : U \ B ⊂ U := by
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      exact ⟨hsub, fun h => (mem_sdiff.mp (h (hb hy))).2 hy⟩
    obtain ⟨R, bs, hr, hsize, hcover, hblock, hpair⟩ := ih _ hstrict
    have hd (C : Finset G) (hc : C ⊆ U \ B) : Disjoint B C :=
      disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp (hc hz)).2 hy
    refine ⟨R, insert B bs, hr.trans hsub, hsize, ?_, ?_, ?_⟩
    · intro y hy
      by_cases h : y ∈ B
      · exact Or.inr ⟨B, mem_insert_self _ _, h⟩
      rcases hcover y (mem_sdiff.mpr ⟨hy, h⟩) with h' | ⟨C, hc, hy'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨C, mem_insert.mpr (Or.inr hc), hy'⟩
    · intro C hc
      rcases mem_insert.mp hc with rfl | hc'
      · exact ⟨hb, hd _ hr, hlo, hhi, hx⟩
      · exact ⟨(hblock C hc').1.trans hsub, (hblock C hc').2⟩
    · intro C hc D he hne
      rcases mem_insert.mp hc with h | hc'
      · subst C
        exact hd D (hblock D ((mem_insert.mp he).resolve_left (Ne.symm hne))).1
      rcases mem_insert.mp he with h | he'
      · subst D
        exact (hd C (hblock C hc').1).symm
      exact hpair C hc' D he' hne

end Q484.Local
