import Mathlib

namespace Q484.Geometry
open Filter Topology

variable {K V G : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup V] [NormedSpace K V] [AddCommGroup G]
  {E : V → G} {t : G → V} {w : V → V}

theorem expLaw_add
    (ha : ∀ᶠ z : V × V in 𝓝 0, E (z.1 + z.2) = E z.1 + E z.2)
    (hg : AnalyticAt K (t ∘ E) 0) (hw : AnalyticAt K w 0) (hw0 : w 0 = 0) :
    AnalyticAt K (fun z : V × V => t (E (w z.1) + E (w z.2))) 0 := by
  have h₁ : AnalyticAt K (fun z : V × V => w z.1) 0 :=
    hw.comp_of_eq ((ContinuousLinearMap.fst K V V).analyticAt 0) rfl
  have h₂ : AnalyticAt K (fun z : V × V => w z.2) 0 :=
    hw.comp_of_eq ((ContinuousLinearMap.snd K V V).analyticAt 0) rfl
  have ht : Tendsto (fun z : V × V => (w z.1, w z.2)) (𝓝 0) (𝓝 0) := by
    have h : Tendsto w (𝓝 0) (𝓝 0) := by simpa only [hw0] using hw.continuousAt.tendsto
    exact (h.comp (continuous_fst.tendsto (0 : V × V))).prodMk_nhds
      (h.comp (continuous_snd.tendsto (0 : V × V)))
  have hc : AnalyticAt K (t ∘ E) (w (0 : V) + w 0) := by simpa [hw0] using hg
  have hsum : AnalyticAt K (fun z : V × V => t (E (w z.1 + w z.2))) 0 :=
    hc.comp_of_eq (h₁.add h₂) rfl
  apply hsum.congr
  filter_upwards [ht.eventually ha] with z hz
  exact congrArg t hz

theorem expLaw_neg
    (ha : ∀ᶠ z : V × V in 𝓝 0, E (z.1 + z.2) = E z.1 + E z.2)
    (h0 : E 0 = 0) (hg : AnalyticAt K (t ∘ E) 0)
    (hw : AnalyticAt K w 0) (hw0 : w 0 = 0) :
    AnalyticAt K (fun x : V => t (-E (w x))) 0 := by
  have ht : Tendsto (fun x => (w x, -w x)) (𝓝 0) (𝓝 0) := by
    have h : Tendsto w (𝓝 0) (𝓝 0) := by simpa only [hw0] using hw.continuousAt.tendsto
    exact h.prodMk_nhds (by simpa only [neg_zero] using h.neg)
  have hc : AnalyticAt K (t ∘ E) (-w 0) := by simpa [hw0] using hg
  have hneg : AnalyticAt K (fun x => t (E (-w x))) 0 := hc.comp_of_eq hw.neg rfl
  apply hneg.congr
  filter_upwards [ht.eventually ha] with x hx
  change E (w x + -w x) = E (w x) + E (-w x) at hx
  rw [add_neg_cancel, h0] at hx
  exact congrArg t (eq_neg_of_add_eq_zero_right hx.symm)

end Q484.Geometry
