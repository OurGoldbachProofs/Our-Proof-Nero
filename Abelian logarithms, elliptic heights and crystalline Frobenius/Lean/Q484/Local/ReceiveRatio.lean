import Q484.Division.ReceivePadic

namespace Q484.Local
open NumberField IsDedekindDomain Q484.Division

theorem receiveRatio {Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (v : ↥(primesOverFinset place (𝓞 F)))
    (j N : ℕ) (hn : ¬p ∣ N) :
    ‖algebraMap F (receiveField F p place v) ((j : F) / N)‖ ≤ 1 := by
  have h : ‖(N : receiveField F p place v)‖ = ‖(N : ℚ_[p])‖ := by
    simpa only [map_natCast] using norm_algebraMap' (receiveField F p place v) (N : ℚ_[p])
  have hu : ‖(N : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn)
  rw [map_div₀, map_natCast, map_natCast, norm_div, h, hu, div_one]
  exact IsUltrametricDist.norm_natCast_le_one _ j

end Q484.Local
