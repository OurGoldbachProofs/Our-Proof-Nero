import Mathlib

namespace Q484.Readout
open Filter Topology

theorem directional_taylor {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ}
    (hf : HasFPowerSeriesAt f p 0) (z : Fin d → ℂ) (n : ℕ) :
    p n (fun _ => z) = iteratedDeriv n (fun u : ℂ => f (u • z)) 0 / (n.factorial : ℂ) := by
  let a := fun m : ℕ => p m (fun _ => z)
  have h : HasFPowerSeriesAt (fun u : ℂ => f (u • z))
      (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    obtain ⟨r, hr⟩ := hf
    have ht : Tendsto (fun u : ℂ => u • z) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun u : ℂ => u • z) := by fun_prop
      simpa only [zero_smul] using hc.tendsto 0
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [ht (Metric.eball_mem_nhds _ hr.r_pos)] with u hu
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars]
    have hs := hr.hasSum hu
    rw [zero_add] at hs
    refine hs.congr_fun fun m => ?_
    simpa [a] using ((p m).map_smul_univ (fun _ => u) (fun _ => z)).symm
  have he := h.eq_formalMultilinearSeries h.analyticAt.hasFPowerSeriesAt
  simpa only [FormalMultilinearSeries.coeff_ofScalars, a] using
    congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff n) he

end Q484.Readout

