import Q484.HeightGrid.OrbitDifferent

namespace Q484.Height
open NumberField

set_option maxHeartbeats 1000000 in
/-- At a prime over v the different exponent is strictly smaller than
the ramification index times one plus the v-adic order of the degree. -/

theorem orbit_different_exponent (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (v : Ideal (𝓞 K)) [hv : v.IsMaximal] (w : Ideal (𝓞 L)) [w.IsPrime] [w.LiesOver v] :
    multiplicity w (differentIdeal (𝓞 K) (𝓞 L)) <
      w.ramificationIdx (𝓞 K) *
        (multiplicity v (Ideal.span {(Module.finrank K L : 𝓞 K)}) + 1) := by
  have hn : (Module.finrank K L : 𝓞 K) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne'
  have hf := Ideal.finiteMultiplicity hv.ne_top (Ideal.span_singleton_eq_bot.not.mpr hn)
  by_contra! he
  have hx := orbit_trace_power K L v (NeZero.ne v) w _
    (Ideal.dvd_iff_le.mp (pow_dvd_of_le_multiplicity he))
  exact hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
    (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hx))

end Q484.Height
