import Mathlib

namespace Q484.Curve
open Filter Topology

theorem local_inverse_additive {G V : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (t : G → V) (exp : V → G) (tend : Tendsto t (𝓝 0) (𝓝 0))
    (left : ∀ᶠ x in 𝓝 0, exp (t x) = x)
    (right : ∀ᶠ z in 𝓝 0, t (exp z) = z)
    (ha : ∀ᶠ z in 𝓝 (0 : V × V), exp (z.1 + z.2) = exp z.1 + exp z.2) :
    ∃ W ∈ 𝓝 (0 : G), ∀ x ∈ W, ∀ y ∈ W, t (x+y) = t x + t y := by
  have add : ∀ᶠ x in 𝓝 (0 : G × G),
      t (x.1 + x.2) = t x.1 + t x.2 := by
    have hf : Tendsto (@Prod.fst G G) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
    have hg : Tendsto (@Prod.snd G G) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
    have hpair : Tendsto (fun x : G × G => (t x.1, t x.2)) (𝓝 0) (𝓝 0) :=
      (tend.comp hf).prodMk_nhds (tend.comp hg)
    have hsum : Tendsto (fun x : G × G => t x.1 + t x.2) (𝓝 0) (𝓝 0) := by
      simpa only [zero_add,Function.comp_def] using (tend.comp hf).add (tend.comp hg)
    filter_upwards [hf.eventually left,hg.eventually left,hpair.eventually ha,hsum.eventually right]
      with x hx hy hxy hright'
    change exp (t x.1 + t x.2) = exp (t x.1) + exp (t x.2) at hxy
    rw [hxy,hx,hy] at hright'
    exact hright'
  change {x : G × G | t (x.1 + x.2) = t x.1 + t x.2} ∈
    𝓝 ((0 : G), (0 : G)) at add
  rw [nhds_prod_eq] at add
  obtain ⟨S,hS,T,hT,sub⟩ := Filter.mem_prod_iff.mp add
  exact ⟨S ∩ T,inter_mem hS hT,fun x hx y hy =>
    sub (show (x,y) ∈ S ×ˢ T from ⟨hx.1,hy.2⟩)⟩

end Q484.Curve
