import Mathlib

namespace Q484.Criterion

open Finset
open scoped Classical

/-- A translate of the stabilizer injects into its complement. -/
theorem half_move {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    (x : X) (h : ∃ a : G, a • x ≠ x) :
    Fintype.card G ≤ 2 * (univ.filter (fun g : G => ¬ g • x = x)).card := by
  obtain ⟨a, ha⟩ := h
  have hi : (univ.filter (fun g : G => g • x = x)).card ≤
      (univ.filter (fun g : G => ¬ g • x = x)).card := by
    apply card_le_card_of_injOn (fun g => a * g)
    · intro g hg
      change a * g ∈ univ.filter (fun g : G => ¬ g • x = x)
      exact mem_filter.mpr ⟨mem_univ _, by rw [mul_smul, (mem_filter.mp hg).2]; exact ha⟩
    · intro g _ k _ he
      exact mul_left_cancel he
  have ht := card_filter_add_card_filter_not (s := (univ : Finset G))
    (fun g : G => g • x = x)
  rw [card_univ] at ht
  omega

theorem incidence_swap {G I : Type*} (s : Finset G) (t : Finset I) (R : G → I → Prop) :
    (∑ g ∈ s, (t.filter (R g)).card) =
      ∑ i ∈ t, (s.filter (fun g => R g i)).card := by
  simp only [card_filter]
  exact sum_comm

/-- At least a third of rows hit at least a quarter of columns. -/
theorem many_move {G I : Type*} (s : Finset G) (t : Finset I) (ht : t.Nonempty)
    (R : G → I → Prop) (h : ∀ i ∈ t, s.card ≤ 2 * (s.filter (fun g => R g i)).card) :
    s.card ≤ 3 * (s.filter (fun g => t.card ≤ 4 * (t.filter (R g)).card)).card := by
  have lower := sum_le_sum h
  rw [sum_const, smul_eq_mul, ← mul_sum, ← incidence_swap s t R] at lower
  have upper : (∑ g ∈ s, 4 * (t.filter (R g)).card) ≤
      ∑ g ∈ s, (t.card + 3 * t.card *
        (if t.card ≤ 4 * (t.filter (R g)).card then 1 else 0)) := by
    apply sum_le_sum
    intro g _
    have := card_filter_le t (R g)
    split <;> simp <;> omega
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at upper
  apply le_of_mul_le_mul_left _ (card_pos.mpr ht)
  rw [card_filter]
  nlinarith

/-- A common column realizes at least the average number of incidences. -/
theorem exists_column {G I : Type*} (s : Finset G) (t : Finset I) (ht : t.Nonempty)
    (R : G → I → Prop) :
    ∃ i ∈ t, (∑ g ∈ s, (t.filter (R g)).card) ≤
      t.card * (s.filter (fun g => R g i)).card := by
  obtain ⟨i, hi, hm⟩ := exists_max_image t (fun j => (s.filter (fun g => R g j)).card) ht
  refine ⟨i, hi, ?_⟩
  rw [incidence_swap]
  simpa only [sum_const, smul_eq_mul] using sum_le_sum hm

end Q484.Criterion

