import Mathlib

namespace Q484.Rank
open Filter Topology

theorem derivative_recover {K E G : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
    [AddCommGroup G] [TopologicalSpace G]
    (f : G →+ E) (exp : E → G) (g : G →+ G) (c : G → E) (T : E →L[K] E)
    (hf : Continuous f) (he : ContinuousAt exp 0) (he0 : exp 0 = 0)
    (hg : Continuous g) (hinv : ∀ᶠ x in 𝓝 0, exp (f x) = x)
    (hc : HasStrictFDerivAt (fun v => c (exp v)) (ContinuousLinearMap.id K E) 0)
    (ht : HasFDerivAt (fun v => c (g (exp v))) T 0) :
    HasFDerivAt (fun v => f (g (exp v))) T 0 := by
  let chart := fun v => c (exp v)
  let i := ContinuousLinearEquiv.refl K E
  have h : HasStrictFDerivAt chart (i : E →L[K] E) 0 := hc
  let s := h.localInverse chart i 0
  have hs : HasFDerivAt s (ContinuousLinearMap.id K E) (chart 0) :=
    h.to_localInverse.hasFDerivAt
  have hs' : HasFDerivAt s (ContinuousLinearMap.id K E) (c (g (exp 0))) := by
    rw [he0, map_zero, ← he0]
    exact hs
  have hge : Tendsto (fun v => g (exp v)) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, he0, map_zero] using
      (hg.continuousAt.comp (x := (0 : E)) he).tendsto
  have hfg : Tendsto (fun v => f (g (exp v))) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using
      (hf.tendsto 0).comp hge
  have hd : HasFDerivAt (fun v => s (c (g (exp v)))) T 0 := by
    have hcomp := hs'.comp (0 : E) ht
    simpa only [ContinuousLinearMap.id_comp, Function.comp_def] using hcomp
  apply hd.congr_of_eventuallyEq
  filter_upwards [hge.eventually hinv, hfg.eventually h.eventually_left_inverse] with v hv hv'
  change s (c (exp (f (g (exp v))))) = f (g (exp v)) at hv'
  rw [hv] at hv'
  exact hv'.symm

end Q484.Rank
