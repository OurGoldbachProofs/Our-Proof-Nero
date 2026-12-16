import Mathlib

namespace Q484.Local
open scoped ENNReal Topology

/-- Identity on a common chart disk follows from the germ at its center.
This works also for totally disconnected ultrametric balls. -/
theorem flow_identity {K : Type*} [NontriviallyNormedField K]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace K F]
    {f g : K → F} {p q : FormalMultilinearSeries K K F} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p 0 r)
    (hg : HasFPowerSeriesOnBall g q 0 r)
    (he : f =ᶠ[𝓝 0] g) :
    p = q ∧ Set.EqOn f g (Metric.eball 0 r) := by
  have hpq : p = q :=
    (hf.hasFPowerSeriesAt.congr he).eq_formalMultilinearSeries hg.hasFPowerSeriesAt
  subst q
  refine ⟨rfl, ?_⟩
  intro z hz
  simpa only [zero_add] using (hf.hasSum hz).unique (hg.hasSum hz)

/-- Overlap of multivariate translation charts. Uniqueness applies to
diagonal evaluations of all homogeneous terms, even in positive characteristic. -/
theorem flow_identity_chart {K : Type*} [NontriviallyNormedField K]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    [NormedAddCommGroup F] [NormedSpace K F]
    {f g : E → F} {p q : FormalMultilinearSeries K E F} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p 0 r)
    (hg : HasFPowerSeriesOnBall g q 0 r)
    (he : f =ᶠ[𝓝 0] g) :
    Set.EqOn f g (Metric.eball 0 r) := by
  have hz : HasFPowerSeriesAt (0 : E → F) (p - q) 0 := by
    simpa only [sub_self] using (hf.hasFPowerSeriesAt.congr he).sub hg.hasFPowerSeriesAt
  intro z h
  have hd : (fun n => p n (fun _ => z)) = (fun n => q n (fun _ => z)) := by
    funext n
    exact sub_eq_zero.mp (hz.apply_eq_zero n z)
  have hs := hf.hasSum h
  rw [hd] at hs
  simpa only [zero_add] using hs.unique (hg.hasSum h)

end Q484.Local

