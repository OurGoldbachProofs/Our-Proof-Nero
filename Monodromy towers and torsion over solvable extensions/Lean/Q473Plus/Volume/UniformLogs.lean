import Q473Plus.Volume.FixedCone

namespace Q473Plus.Volume

open scoped Classical

theorem uniform_log_exponent {I G : Type} [Fintype I] [Group G] (T : I → G) :
    ∃ b : ℕ, 0 < b ∧ (∀ i, IsOfFinOrder (T i) → orderOf (T i) ∣ b) ∧
      ∀ i, IsOfFinOrder (T i) → T i ^ b = 1 := by
  let s := Finset.univ.filter fun i => IsOfFinOrder (T i)
  let b := ∏ i ∈ s, orderOf (T i)
  have hb : 0 < b := Finset.prod_pos fun i hi => (Finset.mem_filter.mp hi).2.orderOf_pos
  have hd : ∀ i, IsOfFinOrder (T i) → orderOf (T i) ∣ b := by
    intro i hi
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  exact ⟨b, hb, hd, fun i hi => orderOf_dvd_iff_pow_eq_one.mp (hd i hi)⟩

theorem uniform_zero_logs {I G V κ : Type} [Fintype I] [Group G]
    [AddCommGroup V] [Module ℚ V] (T : I → G) (v : I → V)
    (forms : κ → V →ₗ[ℚ] ℚ)
    (separates : ∀ x, (∀ k, forms k x = 0) → x = 0)
    (finite : ∀ i, v i = 0 → IsOfFinOrder (T i)) :
    ∃ b : ℕ, 0 < b ∧ ∀ i, (∀ k, forms k (v i) = 0) → T i ^ b = 1 := by
  obtain ⟨b, hb, _, power⟩ := uniform_log_exponent T
  exact ⟨b, hb, fun i h => power i (finite i (separates _ h))⟩

end Q473Plus.Volume
