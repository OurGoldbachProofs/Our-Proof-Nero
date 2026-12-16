import Mathlib

namespace Q484.Spectral

/- Appendix B, lines 5188–5193. The two finite sets index occurrences,
so repeated equal entries in a product are allowed. -/
theorem discard_product {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (G : ι → ℝ) (Z : κ → ℝ) (q b d : ℕ)
    (hg : ∀ i, ∃ a : ℤ, G i = 2 ^ q * (a : ℝ))
    (hz : ∀ j, ∃ a : ℤ, Z j = (a : ℝ) / 2 ^ b)
    (hd : d + t.card * b ≤ s.card * q) :
    ∃ a : ℤ, (∏ i ∈ s, G i) * (∏ j ∈ t, Z j) = 2 ^ d * (a : ℝ) := by
  choose g hg' using hg
  choose z hz' using hz
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd
  refine ⟨2 ^ r * (∏ i ∈ s, g i) * (∏ j ∈ t, z j), ?_⟩
  simp only [hg', hz', Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Finset.prod_const, ← pow_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_prod]
  rw [Nat.mul_comm q s.card, Nat.mul_comm b t.card, hr, pow_add, pow_add]
  field_simp
  <;> ring

theorem discard_exact {n k q b : ℕ}
    (G : Fin k → ℝ) (Z : Fin (n - k) → ℝ)
    (hg : ∀ i, ∃ a : ℤ, G i = 2 ^ q * (a : ℝ))
    (hz : ∀ j, ∃ a : ℤ, Z j = (a : ℝ) / 2 ^ b)
    (h : (n - k) * b ≤ k * q) :
    ∃ a : ℤ, (∏ i, G i) * (∏ j, Z j) = 2 ^ (k * q - (n - k) * b) * (a : ℝ) := by
  apply discard_product _ _ _ _ q b _ hg hz
  simpa using (Nat.sub_add_cancel h).le

theorem discard_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (d : ℕ)
    (hf : ∀ i ∈ s, ∃ a : ℤ, f i = 2 ^ d * (a : ℝ)) :
    ∃ a : ℤ, (∑ i ∈ s, f i) = 2 ^ d * (a : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := hf i (Finset.mem_insert_self _ _)
    obtain ⟨b, hb⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact ⟨a + b, by rw [Finset.sum_insert hi, ha, hb, Int.cast_add, mul_add]⟩

theorem discard_threshold (n k q b : ℕ) (u : ℝ) (hk : k ≤ n)
    (hu : u * n ≤ k) (h : (n - k) * b ≤ k * q) :
    ⌈(u * q - (1 - u) * b) * n⌉₊ + (n - k) * b ≤ k * q := by
  suffices ⌈(u * q - (1 - u) * b) * n⌉₊ ≤ k * q - (n - k) * b by omega
  apply Nat.ceil_le.mpr
  rw [Nat.cast_sub h, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk]
  nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℝ) ≤ q + (b : ℝ))]

end Q484.Spectral
