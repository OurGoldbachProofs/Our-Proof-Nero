import Mathlib

namespace Q484.Height
open Filter Topology

theorem bernardi_exp_local_add {E K : Type*} [AddGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [NormedField K] (e : K → E) (l : E → K)
    (h0 : Tendsto l (𝓝 0) (𝓝 0))
    (ha : ∀ᶠ z : K × K in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2)
    (hl : ∀ᶠ z in 𝓝 0, l (e z) = z)
    (hr : ∀ᶠ A in 𝓝 0, e (l A) = A) :
    ∀ᶠ a : E × E in 𝓝 0, l (a.1+a.2) = l a.1 + l a.2 := by
  have f : Tendsto (fun a : E × E => a.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have g : Tendsto (fun a : E × E => a.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  have pair : Tendsto (fun a : E × E => (l a.1,l a.2)) (𝓝 0) (𝓝 0) :=
    (h0.comp f).prodMk_nhds (h0.comp g)
  have sum : Tendsto (fun a : E × E => l a.1 + l a.2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_add, Function.comp_def] using (h0.comp f).add (h0.comp g)
  filter_upwards [f.eventually hr, g.eventually hr, pair.eventually ha, sum.eventually hl]
    with a h₁ h₂ h₃ h₄
  change e (l a.1 + l a.2) = e (l a.1) + e (l a.2) at h₃
  change l (e (l a.1 + l a.2)) = l a.1 + l a.2 at h₄
  rw [h₃,h₁,h₂] at h₄
  exact h₄

end Q484.Height
