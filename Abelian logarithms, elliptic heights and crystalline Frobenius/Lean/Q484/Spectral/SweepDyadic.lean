import Q484.Spectral.Discard

namespace Q484.Spectral
open scoped Classical

/-- The signed contractions are indexed by an arbitrary finite set of
summands. Each summand has one dyadic entry for every occurrence. -/
theorem sweep_error_denominator {ι : Type*} (s : Finset ι) (n b : ℕ)
    (F : ι → Fin n → ℝ) (c : ι → ℤ)
    (hf : ∀ i ∈ s, ∀ j, ∃ a : ℤ, F i j = (a : ℝ) / 2 ^ b) :
    ∃ a : ℤ, (∑ i ∈ s, (c i : ℝ) * ∏ j, F i j) = (a : ℝ) / 2 ^ (b * n) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    choose z hz using hf i (Finset.mem_insert_self _ _)
    refine ⟨c i * (∏ j, z j) + a, ?_⟩
    rw [Finset.sum_insert hi, ha]
    simp only [hz, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, Int.cast_add, Int.cast_mul, Int.cast_prod,
      add_div, mul_div_assoc]

/-- Expand the retained terms, marking exactly the G positions by K.
The complement can include both Z and E entries. -/
theorem sweep_large_divisibility {ι : Type*} (s : Finset ι) (n q b : ℕ) (u : ℝ)
    (K : ι → Finset (Fin n)) (G Z : ι → Fin n → ℝ) (c : ι → ℤ)
    (hg : ∀ i ∈ s, ∀ j, ∃ a : ℤ, G i j = 2 ^ q * (a : ℝ))
    (hz : ∀ i ∈ s, ∀ j, ∃ a : ℤ, Z i j = (a : ℝ) / 2 ^ b)
    (hu : 0 ≤ u * q - (1 - u) * b)
    (hk : ∀ i ∈ s, u * n < (K i).card) :
    ∃ a : ℤ, (∑ i ∈ s, (c i : ℝ) *
      ((∏ j ∈ K i, G i j) * ∏ j ∈ (K i)ᶜ, Z i j)) =
      2 ^ ⌈(u * q - (1 - u) * b) * n⌉₊ * (a : ℝ) := by
  apply discard_sum
  intro i hi
  have hkn : (K i).card ≤ n := by simpa using (K i).card_le_univ
  have hd : (n - (K i).card) * b ≤ (K i).card * q := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul, Nat.cast_sub hkn, Nat.cast_mul]
    nlinarith [mul_nonneg hu (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_right (hk i hi).le (by positivity : (0 : ℝ) ≤ q + (b : ℝ))]
  have ht := discard_threshold n (K i).card q b u hkn (hk i hi).le hd
  obtain ⟨a, ha⟩ := discard_product (K i) (K i)ᶜ (G i) (Z i) q b
    ⌈(u * q - (1 - u) * b) * n⌉₊ (hg i hi) (hz i hi)
    (by simpa only [Finset.card_compl, Fintype.card_fin] using ht)
  exact ⟨c i * a, by rw [ha, Int.cast_mul, mul_left_comm]⟩

end Q484.Spectral
