import Mathlib

namespace Q473Plus.Exact
open Filter Topology
variable {K E A : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup A] [NormedSpace K A]

theorem lineSeries (F : FormalMultilinearSeries K E A) (f : E → A)
    (h : ∀ᶠ z in 𝓝 (0 : E), HasSum (fun n => F n fun _ => z) (f z)) (x : E) :
    HasFPowerSeriesAt (fun t : K => f (t • x))
      (F.compContinuousLinearMap ((ContinuousLinearMap.id K K).smulRight x)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  have ht : Tendsto (fun t : K => t • x) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (show Tendsto (fun t : K => t) (𝓝 0) (𝓝 0) from tendsto_id).smul_const x
  filter_upwards [ht.eventually h] with t ht
  simp only [zero_add,← FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    FormalMultilinearSeries.compContinuousLinearMap_apply,Function.comp_def,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply]
  exact ht

theorem lineUnique (F : FormalMultilinearSeries K E A) (f : E → A)
    (h : ∀ᶠ z in 𝓝 (0 : E), HasSum (fun n => F n fun _ => z) (f z)) (x : E)
    (q : FormalMultilinearSeries K K A) (g : K → A) (hq : HasFPowerSeriesAt g q 0)
    (eq : ∀ᶠ t in 𝓝 (0 : K), f (t • x) = g t) (n : ℕ) :
    F n (fun _ => x) = q.coeff n := by
  have he := (lineSeries F f h x).eq_formalMultilinearSeries_of_eventually hq eq
  rw [← he]
  simp only [FormalMultilinearSeries.coeff,FormalMultilinearSeries.compContinuousLinearMap_apply,
    Function.comp_def,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    Pi.one_apply,one_smul]

end Q473Plus.Exact
