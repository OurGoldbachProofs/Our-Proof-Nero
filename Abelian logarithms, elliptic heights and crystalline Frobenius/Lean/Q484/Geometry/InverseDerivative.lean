import Mathlib

namespace Q484.Geometry
open Filter Topology

variable {K V : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup V] [NormedSpace K V]

theorem inverse_derivative {F : V × V → V} {I : V → V}
    (ha : AnalyticAt K F 0) (hd : ∀ z : V × V, fderiv K F 0 z = z.1 + z.2)
    (hi : AnalyticAt K I 0) (h0 : I 0 = 0)
    (hinv : ∀ᶠ x : V in 𝓝 0, F (x, I x) = 0) :
    ∀ x : V, fderiv K I 0 x = -x := by
  have hf : HasFDerivAt F (fderiv K F 0) ((fun x : V => (x, I x)) 0) := by
    change HasFDerivAt F _ (0, I 0)
    rw [h0]
    exact ha.differentiableAt.hasFDerivAt
  have hp := (hasFDerivAt_id (𝕜 := K) (0 : V)).prodMk hi.differentiableAt.hasFDerivAt
  have he := (hf.comp (0 : V) hp).congr_of_eventuallyEq
    (show (fun _ : V => (0 : V)) =ᶠ[𝓝 0] F ∘ (fun x => (x, I x)) from
      hinv.mono fun _ h => h.symm)
  have hz := he.unique (hasFDerivAt_const (𝕜 := K) (0 : V) (0 : V))
  intro x
  have h : fderiv K F 0 (x, fderiv K I 0 x) = 0 := DFunLike.congr_fun hz x
  rw [hd] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)

theorem inverse_fderiv_eq_neg_id {F : V × V → V} {I : V → V}
    (ha : AnalyticAt K F 0) (hd : ∀ z : V × V, fderiv K F 0 z = z.1 + z.2)
    (hi : AnalyticAt K I 0) (h0 : I 0 = 0)
    (hinv : ∀ᶠ x : V in 𝓝 0, F (x, I x) = 0) :
    fderiv K I 0 = -ContinuousLinearMap.id K V :=
  ContinuousLinearMap.ext (inverse_derivative ha hd hi h0 hinv)

end Q484.Geometry
