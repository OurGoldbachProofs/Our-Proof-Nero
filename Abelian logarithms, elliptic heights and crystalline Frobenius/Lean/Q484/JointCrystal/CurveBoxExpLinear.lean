import Q484.HeightGrid.HExp
import Q484.Signed.SigmaProduct

namespace Q484.JointCrystal
open PowerSeries Q484.HeightGrid NormedSpace
open scoped ENNReal

variable {K : Type*} [NontriviallyNormedField K] [CharZero K]

theorem curveBoxExpLinear_coeff (t : K) (n : ℕ) :
    coeff n (hExpSeries (C (-t) * X)) = (-t)^n / (n.factorial : K) := by
  rw [hExpSeries_coeff (by simp), Finset.sum_eq_single n]
  · rw [mul_pow, ← map_pow, coeff_C_mul]
    simp [coeff_X_pow]
  · intro m _ h
    rw [mul_pow, ← map_pow, coeff_C_mul]
    simp [coeff_X_pow, Ne.symm h]
  · simp

theorem curveBoxExpLinear [CompleteSpace K] (t q : K)
    (h : ‖-t*q‖ₑ < (expSeries K K).radius) :
    Signed.SeriesValue q (hExpSeries (C (-t)*X)) (NormedSpace.exp (-t*q)) := by
  have hb : -t*q ∈ Metric.eball (0 : K) (expSeries K K).radius := by
    rwa [Metric.mem_eball, edist_zero_right]
  have he (n : ℕ) : coeff n (hExpSeries (C (-t)*X)) * q^n =
      (-t*q)^n / (n.factorial : K) := by
    rw [curveBoxExpLinear_coeff, mul_pow, div_mul_eq_mul_div]
  unfold Signed.SeriesValue
  simp only [he]
  refine ⟨expSeries_div_hasSum_exp_of_mem_ball K _ hb, ?_⟩
  have hs := (expSeries K K).summable_norm_mul_pow (r := ‖-t*q‖₊) h
  simpa only [expSeries_eq_ofScalars, FormalMultilinearSeries.ofScalars_norm,
    coe_nnNorm, norm_mul, norm_inv, norm_div, norm_pow, div_eq_mul_inv, mul_comm] using hs

end Q484.JointCrystal


