import Q484.Mixed.RationalNorm

namespace Q484.Signed

variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]

theorem sigma_rat_den_norm (x : ℚ) (hx : 1 < ‖(x : K)‖) :
    ‖(x.den : K)‖ * ‖(x : K)‖ = 1 := by
  have hd : 0 < ‖(x.den : K)‖ := norm_pos_iff.mpr (by exact_mod_cast x.den_ne_zero)
  have habs (z : ℤ) : ‖(z : K)‖ = ‖(z.natAbs : K)‖ := by
    cases z <;> simp
    rw [← neg_add_rev, norm_neg]
  rw [Rat.cast_def,norm_div,habs] at hx ⊢
  have hlt : ‖(x.den : K)‖ < 1 := by
    have h := (lt_div_iff₀ hd).mp hx
    rw [one_mul] at h
    exact h.trans_le (IsUltrametricDist.norm_natCast_le_one K _)
  rw [Q484.Mixed.coprime_natCast_norm hlt x.reduced.symm, mul_one_div, div_self hd.ne']

theorem sigma_rat_root_norm (x : ℚ) (hx : 1 < ‖(x : K)‖) {d z : K}
    (hd : d ^ 2 = (x.den : K)) (hz : ‖z‖ ^ 2 * ‖(x : K)‖ = 1) :
    ‖d‖ = ‖z‖ := by
  have he := sigma_rat_den_norm x hx
  rw [← hd,norm_pow] at he
  have hs := mul_right_cancel₀ (show ‖(x : K)‖ ≠ 0 by linarith) (he.trans hz.symm)
  nlinarith [norm_nonneg d, norm_nonneg z]

end Q484.Signed
