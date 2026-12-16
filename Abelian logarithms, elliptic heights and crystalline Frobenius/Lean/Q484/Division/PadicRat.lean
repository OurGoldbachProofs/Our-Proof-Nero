import Q484.Mixed.RationalNorm

namespace Q484.Division

theorem norm_ratCast_eq_padic (p : ℕ) [h : Fact p.Prime]
    (K : Type) [NormedField K] [CharZero K] [IsUltrametricDist K]
    (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) (q : ℚ) :
    ‖(q : K)‖ = ‖(q : ℚ_[p])‖ := by
  have hlarge : 1 < ‖(p : K)⁻¹‖ := by
    rw [norm_inv, hp, inv_inv]
    exact_mod_cast h.out.one_lt
  letI : NontriviallyNormedField K :=
    { ‹NormedField K› with non_trivial := ⟨_, hlarge⟩ }
  have hsmall : ‖(p : K)‖ < 1 := by
    rw [hp, ← Padic.norm_p]
    exact Padic.norm_p_lt_one
  have hn (n : ℕ) : ‖(n : K)‖ = ‖(n : ℚ_[p])‖ := by
    by_cases hz : n = 0
    · simp [hz]
    obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hz p h.out.ne_one
    have hc := h.out.coprime_iff_not_dvd.mpr hm
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow,
      Mixed.coprime_natCast_norm hsmall hc, hp, Nat.cast_mul, Nat.cast_pow,
      norm_mul, norm_pow, Mixed.coprime_natCast_norm (Padic.norm_p_lt_one (p := p)) hc,
      Padic.norm_p]
  have hi (z : ℤ) : ‖(z : K)‖ = ‖(z : ℚ_[p])‖ := by
    cases z with
    | ofNat n => simpa using hn n
    | negSucc n =>
      simp only [Int.cast_negSucc, norm_neg]
      simpa using hn (n + 1)
  rw [Rat.cast_def, Rat.cast_def, norm_div, norm_div, hi, hn]

end Q484.Division
