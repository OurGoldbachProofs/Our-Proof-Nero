import Mathlib
namespace Gaps.Density
open Finset
theorem weighted_sum {α : Type*} (S : Finset α) (T : Finset (Finset ℕ))
    (f : α → Finset ℕ) (B : Finset ℕ → ℕ) (w : Finset ℕ → ℝ)
    (nonneg : ∀ U ∈ T, 0 ≤ w U) (sub : ∀ p ∈ S, f p ∈ T)
    (bound : ∀ U ∈ T, (S.filter (fun p => f p = U)).card ≤ B U) :
    ∑ p ∈ S, w (f p) ≤ ∑ U ∈ T, (B U : ℝ) * w U := by
  rw [← sum_fiberwise_of_maps_to' (g := f) sub w]
  apply sum_le_sum
  intro U hU
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bound U hU)) (nonneg U hU)

theorem union_card (S : Finset (Finset ℕ × Finset ℕ)) (U : Finset ℕ) :
    (S.filter (fun p => p.1 ∪ p.2 = U)).card ≤ 3^U.card := by
  let code (p : Finset ℕ × Finset ℕ) (i : U) : Fin 3 :=
    if i.val ∈ p.1 then if i.val ∈ p.2 then 2 else 1 else 0
  have size : (univ : Finset (↥U → Fin 3)).card = 3^U.card := by
    simp [Fintype.card_fun]
  rw [← size]
  apply card_le_card_of_injOn code (fun _ _ => mem_univ _)
  intro p hp q hq eq
  have ep := (mem_filter.mp hp).2
  have eq' := (mem_filter.mp hq).2
  have same (i : ℕ) : (i ∈ p.1 ↔ i ∈ q.1) ∧ (i ∈ p.2 ↔ i ∈ q.2) := by
    have a : (i ∈ p.1 ∨ i ∈ p.2) ↔ i ∈ U := by rw [← mem_union, ep]
    have b : (i ∈ q.1 ∨ i ∈ q.2) ↔ i ∈ U := by rw [← mem_union, eq']
    by_cases hi : i ∈ U
    · have h := congrFun eq ⟨i,hi⟩
      simp only [code] at h
      split_ifs at h <;> norm_num at h <;> tauto
    · tauto
  exact Prod.ext (Finset.ext fun i => (same i).1) (Finset.ext fun i => (same i).2)

theorem insert_card (S : Finset (Finset ℕ × ℕ)) (U : Finset ℕ)
    (fresh : ∀ p ∈ S, p.2 ∉ p.1) :
    (S.filter (fun p => insert p.2 p.1 = U)).card ≤ U.card := by
  apply card_le_card_of_injOn Prod.snd
  · intro p hp
    change p.2 ∈ U
    rw [← (mem_filter.mp hp).2]
    exact mem_insert_self _ _
  intro p hp q hq eq
  have h := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  apply Prod.ext _ eq
  calc
    p.1 = (insert p.2 p.1).erase p.2 := (erase_insert (fresh p (mem_filter.mp hp).1)).symm
    _ = (insert q.2 q.1).erase q.2 := by rw [h,eq]
    _ = q.1 := erase_insert (fresh q (mem_filter.mp hq).1)

theorem union_sum (S : Finset (Finset ℕ × Finset ℕ)) (T : Finset (Finset ℕ))
    (w : Finset ℕ → ℝ) (nonneg : ∀ U ∈ T, 0 ≤ w U)
    (sub : ∀ p ∈ S, p.1 ∪ p.2 ∈ T) :
    ∑ p ∈ S, w (p.1 ∪ p.2) ≤ ∑ U ∈ T, (3 : ℝ)^U.card * w U := by
  simpa using weighted_sum S T (fun p => p.1 ∪ p.2) (fun U => 3^U.card) w nonneg sub
    (fun U _ => union_card S U)

theorem insert_sum (S : Finset (Finset ℕ × ℕ)) (T : Finset (Finset ℕ))
    (w : Finset ℕ → ℝ) (nonneg : ∀ U ∈ T, 0 ≤ w U)
    (sub : ∀ p ∈ S, insert p.2 p.1 ∈ T) (fresh : ∀ p ∈ S, p.2 ∉ p.1) :
    ∑ p ∈ S, w (insert p.2 p.1) ≤ ∑ U ∈ T, (U.card : ℝ) * w U :=
  weighted_sum S T (fun p => insert p.2 p.1) Finset.card w nonneg sub
    (fun U _ => insert_card S U fresh)
#print axioms union_sum
#print axioms insert_sum
end Gaps.Density
