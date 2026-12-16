import Q484.Signed.SigmaProduct

namespace Q484.Height
open Filter Topology PowerSeries Q484.Signed

variable {K : Type*} [NontriviallyNormedField K]

theorem bernardi_series_zero {F : PowerSeries K} {a : K} (h : SeriesValue 0 F a) :
    constantCoeff F = a := by
  rw [← h.1.tsum_eq, tsum_eq_single 0]
  · simp [coeff_zero_eq_constantCoeff]
  · intro n hn
    rw [zero_pow hn, mul_zero]

theorem bernardi_series_at {P : PowerSeries K} {f : K → K}
    (h : ∀ᶠ z in 𝓝 (0 : K), SeriesValue z P (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars K (fun n => coeff n P)) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards [h] with z hz
  simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
  exact hz.1.congr_fun fun n => mul_comm _ _

theorem bernardi_series_unique {P Q : PowerSeries K} {f : K → K}
    (hp : ∀ᶠ z in 𝓝 (0 : K), SeriesValue z P (f z))
    (hq : ∀ᶠ z in 𝓝 (0 : K), SeriesValue z Q (f z)) :
    P = Q := by
  have e := (bernardi_series_at hp).eq_formalMultilinearSeries
    (bernardi_series_at hq)
  ext n
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun s : FormalMultilinearSeries K K K => s.coeff n) e

theorem bernardi_series_unique_of_exists {P Q : PowerSeries K}
    (h : ∀ᶠ z in 𝓝 (0 : K), ∃ a, SeriesValue z P a ∧ SeriesValue z Q a) :
    P = Q := by
  apply bernardi_series_unique (f := fun z => ∑' n : ℕ, coeff n P * z ^ n)
  · filter_upwards [h] with z hz
    obtain ⟨a, ha, _⟩ := hz
    rwa [ha.1.tsum_eq]
  · filter_upwards [h] with z hz
    obtain ⟨a, ha, hb⟩ := hz
    rwa [ha.1.tsum_eq]

end Q484.Height
