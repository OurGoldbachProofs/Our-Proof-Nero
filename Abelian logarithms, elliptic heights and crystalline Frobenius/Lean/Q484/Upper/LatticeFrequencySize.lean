import Q484.Compression.SeparatedGrid

namespace Q484.Upper
open Q484.Compression Filter

theorem latticeFrequencySize (k₁ c : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {N d n₀ : ℕ}, N = m ^ k₁ → n₀ ≤ c →
      ∀ (q : Fin n₀ → ℕ) (a : Fin n₀),
      tileRows d (∏ j, q j) ≤ m ^ c → (∀ i, q i ≤ m ^ c) →
      ∃ M : ℕ,
        (∀ i, (if i = a then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ M) ∧
        (gridFrequencySet N d q a).card ≤ 2 ^ (m ^ 2) ∧
        M ≤ 2 ^ (m ^ 2) ∧
        ∀ x ∈ gridFrequencySet N d q a, ∀ i, |x i| ≤ (M : ℤ) := by
  filter_upwards [eventually_ge_atTop (c + (k₁ + c) * (c + 1) + 1)] with m hm
  intro N d n₀ hN hn q a ht hq
  subst N
  have hm₀ : 0 < m := by omega
  have poly (e : ℕ) (he : e ≤ m) : m ^ e ≤ 2 ^ (m ^ 2) := by
    calc
      _ ≤ (2 ^ m) ^ e := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
      _ ≤ 2 ^ (m ^ 2) := by
        rw [← pow_mul, pow_two m]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ he)
  have side (i : Fin n₀) : m ^ k₁ * q i ≤ m ^ (k₁ + c) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (hq i)
  have hw (i : Fin n₀) :
      (if i = a then tileRows d (∏ j, q j) else 1) * (m ^ k₁ * q i) ≤
        m ^ (c + (k₁ + c)) := by
    rw [pow_add m c]
    refine Nat.mul_le_mul ?_ (side i)
    split
    · exact ht
    · exact Nat.succ_le_of_lt (pow_pos hm₀ _)
  refine ⟨_, hw, ?_, poly _ ?_, ?_⟩
  · rw [gridFrequencySet_card]
    have hp : (∏ i, (m ^ k₁ * q i)) ≤ (m ^ (k₁ + c)) ^ n₀ := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (Finset.prod_le_prod (s := Finset.univ) (fun i _ => side i))
    refine (Nat.mul_le_mul ht hp).trans ?_
    rw [← pow_mul, ← pow_add]
    apply poly
    have := Nat.mul_le_mul_left (k₁+c) (show n₀ ≤ c+1 by omega)
    omega
  · rw [Nat.mul_succ] at hm
    omega
  · intro x hx i
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    have hh := (distinctFrequency_bound (m ^ k₁) q a j i).le.trans (hw i)
    rw [← Int.natCast_natAbs]
    exact_mod_cast hh

end Q484.Upper

