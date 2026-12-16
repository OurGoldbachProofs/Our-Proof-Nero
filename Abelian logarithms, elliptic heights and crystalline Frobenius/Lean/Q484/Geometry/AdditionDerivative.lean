import Mathlib

namespace Q484.Geometry
open Filter Topology

variable {K V : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup V] [NormedSpace K V]

theorem addition_derivative {F : V × V → V} (ha : AnalyticAt K F 0)
    (hl : ∀ᶠ x : V in 𝓝 0, F (x, 0) = x)
    (hr : ∀ᶠ x : V in 𝓝 0, F (0, x) = x) :
    ∀ z : V × V, fderiv K F 0 z = z.1 + z.2 := by
  have axis (i : V →L[K] V × V) (hi : ∀ᶠ x : V in 𝓝 0, F (i x) = x)
      (x : V) : fderiv K F 0 (i x) = x := by
    have hf : HasFDerivAt F (fderiv K F 0) (i 0) := by
      rw [map_zero]
      exact ha.differentiableAt.hasFDerivAt
    have hcomp := hf.comp (0 : V) i.hasFDerivAt
    have he : HasFDerivAt (fun y : V => y) ((fderiv K F 0).comp i) 0 :=
      hcomp.congr_of_eventuallyEq (show (fun y : V => y) =ᶠ[𝓝 0] F ∘ i from
        hi.mono fun _ h => h.symm)
    have hid := he.unique (hasFDerivAt_id (𝕜 := K) (0 : V))
    exact DFunLike.congr_fun hid x
  rintro ⟨x, y⟩
  have h1 : fderiv K F 0 (x, 0) = x := axis (ContinuousLinearMap.inl K V V) hl x
  have h2 : fderiv K F 0 (0, y) = y := axis (ContinuousLinearMap.inr K V V) hr y
  simpa using (map_add (fderiv K F 0) (x, 0) (0, y)).trans (congrArg₂ (· + ·) h1 h2)

end Q484.Geometry
