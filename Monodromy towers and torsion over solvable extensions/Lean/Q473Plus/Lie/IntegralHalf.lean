import Q473Plus.Lie.ExtendedLayer

namespace Q473Plus.Lie.Grid

theorem integral_half (K : Type) [NormedField K] [IsUltrametricDist K]
    (p : ℕ) [hp : Fact p.Prime] (hlt : ‖(p : K)‖ < 1) :
    ∃ d : integralScalars K, d * 2 = (p : integralScalars K) := by
  rcases hp.out.eq_two_or_odd with h | hodd
  · subst p
    exact ⟨1, by simp⟩
  obtain ⟨k,h⟩ := Nat.odd_iff.mpr hodd
  have hn (n : ℕ) : ‖(n : K)‖ ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))
  have htwo : ‖(2 : K)‖ = 1 := by
    refine le_antisymm (by simpa using hn 2) ?_
    by_contra! hlt'
    have hk : ‖(2 : K) * (k : K)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hn k)).trans_lt hlt'
    have he : (p : K) + -(2 * (k : K)) = 1 := by
      rw [h]
      push_cast
      ring
    have hc := IsUltrametricDist.norm_add_le_max (p : K) (-(2 * (k : K)))
    rw [he, norm_one, norm_neg] at hc
    exact (not_lt_of_ge hc) (max_lt hlt hk)
  have hne : (2 : K) ≠ 0 := norm_pos_iff.mp (by rw [htwo]; exact zero_lt_one)
  refine ⟨⟨(p : K) / 2, ?_⟩, ?_⟩
  · change ‖(p : K) / 2‖ ≤ 1
    rw [norm_div, htwo, div_one]
    exact hlt.le
  · apply Subtype.ext
    have he : ((2 : integralScalars K) : K) = 2 := by
      exact map_ofNat (integralScalars K).subtype 2
    simpa [he] using div_mul_cancel₀ (p : K) hne

theorem integral_prime_smul {K : Type} [NormedField K] [IsUltrametricDist K]
    {r : ℕ} (p : ℕ) (x : Fin r → K) :
    (p : integralScalars K) • x = (p : K) • x := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

end Q473Plus.Lie.Grid
