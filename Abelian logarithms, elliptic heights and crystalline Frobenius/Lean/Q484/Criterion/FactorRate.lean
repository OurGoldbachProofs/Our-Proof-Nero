import Q484.Local.ReceivingCost

namespace Q484.Criterion
open NumberField IsDedekindDomain Q484.Division Q484.Local

theorem factorRate {K : Type} [Field K] [NumberField K]
    (F : Type) [Field F] [NumberField F] [Algebra K F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F))) (B : ℝ) :
    receivingCost p B (FinitePlace.mk (vPrime (NeZero.ne place) v)) / Real.log 2 /
      (ballWeight p (vPrime (NeZero.ne place) v) * (Module.finrank ℚ F : ℝ)) =
      B / Real.log 2 := by
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < Module.finrank ℚ F from Module.finrank_pos).ne'
  apply (div_eq_iff (receive_scale_pos F p place v).ne').mpr
  unfold ballWeight receivingCost
  rw [div_right_comm (-Real.log _) (Module.finrank ℚ F : ℝ) (Real.log p),
    div_mul_cancel₀ _ hd]
  ring

end Q484.Criterion
