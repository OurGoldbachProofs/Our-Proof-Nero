import Q484.Signed.SigmaDenominator

namespace Q484.Signed

/-- The pointwise input to cm_sigma_images. The algebraic denominator d
has the norm of the source sigma value, with no condition on its residue. -/
theorem cm_point_data {K F : Type*} [NormedField K] [IsUltrametricDist K]
    [Field F] [IsAlgClosed F] (ι : F →+* K) (R d : F) {S s e l μ z : K} {n : ℕ}
    (log : K → K) (hS : S ^ 2 = ι R * s ^ (2 * n) * e)
    (he : ‖e - 1‖ < 1) (hs : ‖s‖ = ‖ι d‖) (hz : ‖S - l * z‖ < ‖l * z‖)
    (hd : ι d ≠ 0) (hlog : log e = -l * μ * z ^ 2) :
    ∃ D : F, ‖ι D‖ = ‖l * z‖ ∧
      ι D ≠ 0 ∧ S ≠ 0 ∧ ι R ≠ 0 ∧ ι d ≠ 0 ∧ s ≠ 0 ∧ e ≠ 0 ∧
      ι D ^ 2 = ι R * ι d ^ (2 * n) ∧
      S ^ 2 = ι R * s ^ (2 * n) * e ∧ log e = -l * μ * z ^ 2 := by
  obtain ⟨r,hr,hval⟩ := sigma_algebraic_denominator ι R d hS he hs hz
  have hp := (norm_nonneg _).trans_lt hz
  have hn : S ≠ 0 := norm_pos_iff.mp ((sigma_disc_norm hz).symm ▸ hp)
  have hne : ι R * s ^ (2*n) * e ≠ 0 := hS ▸ pow_ne_zero 2 hn
  refine ⟨r * d^n,hval, norm_pos_iff.mp (by rw [hval]; exact hp), hn,
    left_ne_zero_of_mul (left_ne_zero_of_mul hne), hd,
    norm_pos_iff.mp (by rw [hs]; exact norm_pos_iff.mpr hd),
    right_ne_zero_of_mul hne, ?_, hS, hlog⟩
  rw [← map_pow, mul_pow, hr, ← pow_mul, Nat.mul_comm n 2, map_mul, map_pow]

end Q484.Signed
