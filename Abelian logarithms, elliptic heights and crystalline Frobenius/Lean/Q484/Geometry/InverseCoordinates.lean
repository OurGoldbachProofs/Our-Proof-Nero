import Mathlib

namespace Q484.Geometry
open Filter Topology

variable {K V : Type*} [NontriviallyNormedField K] [NormedAddCommGroup V]
  [NormedSpace K V] [CompleteSpace V]

theorem inverse_coordinates {g : V → V} (hg : g 0 = 0)
    (hd : HasStrictFDerivAt g (ContinuousLinearMap.id K V) 0) :
    ∃ s : V → V, ContinuousAt s 0 ∧ s 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, g (s x) = x) ∧ (∀ᶠ x in 𝓝 0, s (g x) = x) ∧
      (AnalyticAt K g 0 → AnalyticAt K s 0) := by
  let i := ContinuousLinearEquiv.refl K V
  have h : HasStrictFDerivAt g (i : V →L[K] V) 0 := hd
  refine ⟨h.localInverse g i 0, ?_, ?_, ?_, h.eventually_left_inverse, ?_⟩
  · simpa only [hg] using h.localInverse_continuousAt
  · simpa only [hg] using h.localInverse_apply_image
  · simpa only [hg] using h.eventually_right_inverse
  · rintro ⟨p, hp⟩
    let e := h.toOpenPartialHomeomorph g
    have h1 : p 1 = (continuousMultilinearCurryFin1 K V V).symm (i : V →L[K] V) := by
      apply (continuousMultilinearCurryFin1 K V V).injective
      exact (hp.hasFDerivAt.unique h.hasFDerivAt).trans
        ((continuousMultilinearCurryFin1 K V V).apply_symm_apply (i : V →L[K] V)).symm
    have ha : AnalyticAt K (h.localInverse g i 0) (g 0) :=
      (e.hasFPowerSeriesAt_symm h.mem_toOpenPartialHomeomorph_source hp (i := i) h1).analyticAt
    rwa [hg] at ha

end Q484.Geometry
