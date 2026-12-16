import Q484.Division.Receive

namespace Q484.Mixed
open NumberField IsDedekindDomain Q484.Division

private theorem log_order_of_tests (a b d : ℝ) (hd : 0 < d)
    (h : ∀ (n : ℕ) (m : ℤ), n * a - m * d ≤ 0 → n * b - m * d ≤ 0) :
    b ≤ a := by
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (d / (b - a))
  have hgap := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn
  let m := ⌈(n : ℝ) * a / d⌉
  have hlo : (n : ℝ) * a ≤ (m : ℝ) * d := (div_le_iff₀ hd).mp (Int.le_ceil _)
  have hhi : ((m : ℝ) - 1) * d < (n : ℝ) * a := by
    apply (lt_div_iff₀ hd).mp
    exact sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _)
  linarith [h n m (sub_nonpos.mpr hlo)]

private theorem log_test {F L : Type*} [Field F] [NormedField L]
    (σ : F →+* L) (p : ℕ) (hp : 0 < (p : ℝ)) (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (x : F) (hx : x ≠ 0) (n : ℕ) (m : ℤ) :
    ‖σ (x ^ n * (p : F) ^ m)‖ ≤ 1 ↔
      (n : ℝ) * Real.log ‖σ x‖ - (m : ℝ) * Real.log p ≤ 0 := by
  have hpos := norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)
  rw [map_mul, map_pow, map_zpow₀, map_natCast, norm_mul, norm_pow, norm_zpow, hn]
  have h1 : 0 < ‖σ x‖ ^ n := pow_pos hpos _
  have h2 : 0 < (p : ℝ)⁻¹ ^ m := zpow_pos (inv_pos.mpr hp) _
  rw [← Real.log_le_log_iff (mul_pos h1 h2) zero_lt_one, Real.log_one,
    Real.log_mul h1.ne' h2.ne', Real.log_pow, Real.log_zpow, Real.log_inv, mul_neg,
    sub_eq_add_neg]

theorem receiveNorm {K F L : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [NormedField L] [Algebra K L] (p : ℕ) [hp : Fact p.Prime]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F))) (σ : F →ₐ[K] L)
    (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (hc : ∀ x : F, ‖σ x‖ ≤ 1 → (vPrime (NeZero.ne place) v).valuation F x ≤ 1)
    (x : F) : ‖σ x‖ = ‖algebraMap F (receiveField F p place v) x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp'
  let τ := algebraMap F (receiveField F p place v)
  have le (y : F) (hy : y ≠ 0) : Real.log ‖τ y‖ ≤ Real.log ‖σ y‖ := by
    apply log_order_of_tests _ _ _ (Real.log_pos hp')
    intro n m h
    apply (log_test τ p hp0 (receive_norm_cast F p place v) y hy n m).mp
    exact (receive_ball F p place v _).mpr (hc _ ((log_test σ.toRingHom p hp0 hn y hy n m).mpr h))
  have hi := le x⁻¹ (inv_ne_zero hx)
  rw [map_inv₀, map_inv₀, norm_inv, norm_inv, Real.log_inv, Real.log_inv, neg_le_neg_iff] at hi
  have hs := norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)
  have ht := norm_pos_iff.mpr ((map_ne_zero τ).mpr hx)
  exact le_antisymm ((Real.log_le_log_iff hs ht).mp hi)
    ((Real.log_le_log_iff ht hs).mp (le x hx))

end Q484.Mixed
