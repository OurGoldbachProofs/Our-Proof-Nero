import Mathlib
namespace Gaps
open Finset

private theorem incidence_bound {D a b : ℕ} (hab : a < b) (S : Finset ℕ) :
    ((S.powersetCard D).filter (fun A => a ∈ A ∧ b ∈ A)).card ≤ S.card ^ (D-2) := by
  refine le_trans ?_ (Nat.choose_le_pow S.card (D-2))
  rw [← card_powersetCard]
  refine card_le_card_of_injOn (fun A => (A.erase a).erase b) ?_ ?_
  · intro A h
    obtain ⟨hA,ha,hb⟩ := mem_filter.mp h
    obtain ⟨hs,hd⟩ := mem_powersetCard.mp hA
    refine mem_powersetCard.mpr ⟨(erase_subset _ _).trans ((erase_subset _ _).trans hs),?_⟩
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.ne',hb⟩),card_erase_of_mem ha,hd]
    omega
  · intro A hA B hB h
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hA
    obtain ⟨_,ha',hb'⟩ := mem_filter.mp hB
    dsimp only at h
    ext n
    by_cases ea : n = a
    · simp [ea,ha,ha']
    by_cases eb : n = b
    · simp [eb,hb,hb']
    simpa [ea,eb] using (show n ∈ (A.erase a).erase b ↔ n ∈ (B.erase a).erase b from by rw [h])

private theorem distance_sum (a y : ℕ) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    ∑ b ∈ range (y+1), (if a < b then f (b-a) else 0) ≤ ∑ d ∈ Icc 1 y, f d := by
  rw [← sum_filter]
  have inj : Set.InjOn (fun b => b-a) ↑((range (y+1)).filter (a < ·)) := by
    intro b hb c hc e
    have := (mem_filter.mp hb).2
    have := (mem_filter.mp hc).2
    dsimp at e
    omega
  rw [← sum_image inj]
  apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => hf d)
  intro d hd
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
  simp only [mem_filter,mem_range] at hb
  apply mem_Icc.mpr
  omega

theorem pair_sum_bound {y D : ℕ} (_hy : 1 ≤ y) (hD : 2 ≤ D) (f : ℕ → ℝ)
    (hf : ∀ d, 0 ≤ f d) :
    (∑ A ∈ (range (y+1)).powersetCard D, ∑ a ∈ A, ∑ b ∈ A,
        (if a < b then f (b-a) else 0)) ≤
      ((y:ℝ)+1)^(D-1) * ∑ d ∈ Icc 1 y, f d := by
  let S := range (y+1)
  let g (a b : ℕ) := if a < b then f (b-a) else 0
  calc
    _ = ∑ A ∈ S.powersetCard D, ∑ a ∈ S, ∑ b ∈ S,
        (if a ∈ A ∧ b ∈ A then g a b else 0) := by
      apply sum_congr rfl
      intro A hA
      have sub := (mem_powersetCard.mp hA).1
      symm
      refine (sum_subset sub ?_).symm.trans ?_
      · intro a _ ha
        simp [ha]
      · apply sum_congr rfl
        intro a ha
        simp only [ha,true_and]
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ A ∈ S.powersetCard D,
        (if a ∈ A ∧ b ∈ A then g a b else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, ((y:ℝ)+1)^(D-2) * g a b := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      by_cases hab : a < b
      · apply mul_le_mul_of_nonneg_right _ (by simp [g,hab,hf])
        have h := incidence_bound (D:=D) hab S
        simp only [S,card_range] at h
        unfold S
        exact_mod_cast h
      · simp [g,hab]
    _ ≤ ∑ _a ∈ S, ((y:ℝ)+1)^(D-2) * ∑ d ∈ Icc 1 y, f d := by
      refine sum_le_sum fun a _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (distance_sum a y f hf) (by positivity)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc, mul_comm _ (_ ^ _)]
      simp only [S, card_range, Nat.cast_add, Nat.cast_one, ← pow_succ, show D-2+1 = D-1 by omega]

#print axioms pair_sum_bound
end Gaps
