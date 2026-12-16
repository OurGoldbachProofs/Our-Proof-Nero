import Mathlib

namespace Q484.Compression

variable {ι : Type*}

private theorem integer_digits (s : Finset ι) (M : ℕ) :
    ∃ c : ι → ℤ, (∀ i ∈ s, |c i| ≤ (2 * (M : ℤ) + 1) ^ s.card) ∧
      ∀ z : ι → ℤ, (∀ i ∈ s, |z i| ≤ 2 * (M : ℤ)) →
        (∑ i ∈ s, c i * z i) = 0 → ∀ i ∈ s, z i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨c, hc, hd⟩ := ih
    let B := 2 * (M : ℤ) + 1
    have hb : 1 ≤ B := by unfold B; omega
    refine ⟨fun j => if j = i then 1 else B * c j, ?_, ?_⟩
    · intro j hj
      rw [Finset.card_insert_of_notMem hi, pow_succ']
      change |if j = i then (1 : ℤ) else B * c j| ≤ B * B ^ s.card
      split
      · rw [abs_one]
        exact one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hb)
      · rw [abs_mul, abs_of_pos (show 0 < B by omega)]
        exact mul_le_mul_of_nonneg_left (hc j ((Finset.mem_insert.mp hj).resolve_left
          (by assumption))) (by omega)
    · intro z hz hsum
      have hrest : (∑ j ∈ s, (if j = i then 1 else B * c j) * z j) =
          B * ∑ j ∈ s, c j * z j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≠ i := by rintro rfl; contradiction
        simp [hji, mul_assoc]
      rw [Finset.sum_insert hi, hrest] at hsum
      simp only [↓reduceIte, one_mul] at hsum
      have hzi := abs_le.mp (hz i (Finset.mem_insert_self _ _))
      have hzero : z i = 0 := by
        have hdiv : B ∣ z i := ⟨-(∑ j ∈ s, c j * z j), by rw [mul_neg]; omega⟩
        by_contra hn
        have ha : B ∣ |z i| := by
          rcases le_total 0 (z i) with h | h
          · rwa [abs_of_nonneg h]
          · rw [abs_of_nonpos h]
            exact dvd_neg.mpr hdiv
        have he := Int.le_of_dvd (show 0 < |z i| from abs_pos.mpr hn) ha
        have hlt : |z i| < B := abs_lt.mpr (by unfold B; omega)
        exact (not_lt_of_ge he) hlt
      rw [hzero, zero_add] at hsum
      have hs := hd z (fun j hj => hz j (Finset.mem_insert_of_mem hj))
        ((mul_eq_zero.mp hsum).resolve_left (by omega))
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hzero
      · exact hs j hj

/-- A single bounded integer direction separates every pair in the box. -/
theorem integer_direction [Fintype ι] (M : ℕ) :
    ∃ c : ι → ℤ, (∀ i, |c i| ≤ (2 * (M : ℤ) + 1) ^ Fintype.card ι) ∧
      ∀ x y : ι → ℤ, (∀ i, |x i| ≤ (M : ℤ)) → (∀ i, |y i| ≤ (M : ℤ)) →
        x ≠ y → 1 ≤ |(∑ i, c i * x i) - ∑ i, c i * y i| := by
  obtain ⟨c, hc, hd⟩ := integer_digits (Finset.univ : Finset ι) M
  refine ⟨c, fun i => hc i (Finset.mem_univ _), ?_⟩
  intro x y hx hy hne
  by_contra! h
  have he : (∑ i, c i * x i) - ∑ i, c i * y i = 0 := by
    rw [abs_lt] at h
    omega
  rw [← Finset.sum_sub_distrib] at he
  simp only [← mul_sub] at he
  apply hne
  funext i
  apply sub_eq_zero.mp
  exact hd (fun j => x j - y j) (fun j _ => by
    have hx' := abs_le.mp (hx j)
    have hy' := abs_le.mp (hy j)
    apply abs_le.mpr
    omega) he i (Finset.mem_univ _)

end Q484.Compression
