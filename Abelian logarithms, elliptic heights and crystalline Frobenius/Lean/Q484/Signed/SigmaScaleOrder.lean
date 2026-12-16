import Q484.Signed.SigmaTranslatePull

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [Field K]

private theorem sigma_scale_order_series (l : Kˣ) (a : PowerSeries K) :
    (sigmaLaurentScale l (algebraMap (PowerSeries K) (LaurentSeries K) a)).order =
      (algebraMap (PowerSeries K) (LaurentSeries K) a).order := by
  by_cases ha : a = 0
  · simp [ha]
  have hn : algebraMap (PowerSeries K) (LaurentSeries K) a ≠ 0 := fun h =>
    ha (IsFractionRing.injective (PowerSeries K) (LaurentSeries K) (h.trans (map_zero _).symm))
  have hn' := (map_ne_zero_iff _ (sigmaLaurentScale l).injective).mpr hn
  apply le_antisymm
  · rw [HahnSeries.le_order_iff_forall hn]
    intro i hi
    have he := HahnSeries.coeff_eq_zero_of_lt_order hi
    rw [sigmaLaurentScale_series] at he
    change ((rescale (l : K) a : PowerSeries K) : LaurentSeries K).coeff i = 0 at he
    change (a : LaurentSeries K).coeff i = 0
    rw [PowerSeries.coeff_coe] at he ⊢
    split_ifs at he ⊢
    · rfl
    rw [coeff_rescale] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ l.ne_zero)
  · rw [HahnSeries.le_order_iff_forall hn']
    intro i hi
    have he := HahnSeries.coeff_eq_zero_of_lt_order hi
    rw [sigmaLaurentScale_series]
    change ((rescale (l : K) a : PowerSeries K) : LaurentSeries K).coeff i = 0
    change (a : LaurentSeries K).coeff i = 0 at he
    rw [PowerSeries.coeff_coe] at he ⊢
    split_ifs at he ⊢
    · rfl
    rw [coeff_rescale, he, mul_zero]

theorem sigma_scale_order (l : Kˣ) (z : LaurentSeries K) :
    (sigmaLaurentScale l z).order = z.order := by
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (PowerSeries K) z
  have hn : algebraMap (PowerSeries K) (LaurentSeries K) b ≠ 0 := by
    intro h
    rw [h,div_zero] at e
    exact hz e.symm
  have h := (eq_div_iff hn).mp e.symm
  have hs := congrArg (sigmaLaurentScale l) h
  rw [map_mul] at hs
  have he := congrArg HahnSeries.order hs
  rw [HahnSeries.order_mul ((map_ne_zero_iff _ (sigmaLaurentScale l).injective).mpr hz)
    ((map_ne_zero_iff _ (sigmaLaurentScale l).injective).mpr hn),
    sigma_scale_order_series, sigma_scale_order_series, ← h, HahnSeries.order_mul hz hn] at he
  exact add_right_cancel he

end Q484.Signed

