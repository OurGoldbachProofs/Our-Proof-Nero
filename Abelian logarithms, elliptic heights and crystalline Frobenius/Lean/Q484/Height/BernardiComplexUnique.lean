import Q484.Signed.SigmaProduct

namespace Q484.Height
open Filter Topology PowerSeries Q484.Signed

theorem bernardi_complex_series_at {P : PowerSeries ℂ} {f : ℂ → ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), SeriesValue z P (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ (fun n => coeff n P)) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards [h] with z hz
  simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
  exact hz.1.congr_fun fun n => mul_comm _ _

theorem bernardi_complex_unique {P Q : PowerSeries ℂ} {f : ℂ → ℂ}
    (hp : ∀ᶠ z in 𝓝 (0 : ℂ), SeriesValue z P (f z))
    (hq : ∀ᶠ z in 𝓝 (0 : ℂ), SeriesValue z Q (f z)) :
    P = Q := by
  have e := (bernardi_complex_series_at hp).eq_formalMultilinearSeries
    (bernardi_complex_series_at hq)
  ext n
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s.coeff n) e

theorem bernardi_complex_unique_of_exists {P Q : PowerSeries ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ a, SeriesValue z P a ∧ SeriesValue z Q a) :
    P = Q := by
  apply bernardi_complex_unique (f := fun z => ∑' n : ℕ, coeff n P * z ^ n)
  · filter_upwards [h] with z hz
    obtain ⟨a, ha, _⟩ := hz
    rwa [ha.1.tsum_eq]
  · filter_upwards [h] with z hz
    obtain ⟨a, ha, hb⟩ := hz
    rwa [ha.1.tsum_eq]

end Q484.Height
