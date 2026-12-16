import Mathlib

namespace Q484.JointCrystal
open Filter Topology

theorem curveBoxJetRatio {K α : Type*} [NormedField K] {l : Filter α} [l.NeBot]
    {t r f g : α → K} {m u v a b : K}
    (ht : Tendsto t l (𝓝 0)) (hn : ∀ᶠ i in l, t i ≠ 0)
    (hr : Tendsto r l (𝓝 0)) (hf : Tendsto f l (𝓝 u)) (hg : Tendsto g l (𝓝 v))
    (df : Tendsto (fun i => (f i-u)/t i) l (𝓝 a))
    (dg : Tendsto (fun i => (g i-v)/t i) l (𝓝 b))
    (law : ∀ᶠ i in l, f i*(1-t i*(m+r i)) = g i) :
    u = v ∧ a-b = v*m := by
  have lim := hf.mul ((ht.mul (hr.const_add m)).const_sub 1)
  rw [add_zero,zero_mul,sub_zero,mul_one] at lim
  have eq : u = v := tendsto_nhds_unique (lim.congr' law) hg
  subst u
  refine ⟨rfl,tendsto_nhds_unique (df.sub dg) ?_⟩
  have prod := hf.mul (hr.const_add m)
  rw [add_zero] at prod
  apply prod.congr'
  filter_upwards [law,hn] with i e h
  rw [← e,← sub_div]
  field_simp
  ring

end Q484.JointCrystal
