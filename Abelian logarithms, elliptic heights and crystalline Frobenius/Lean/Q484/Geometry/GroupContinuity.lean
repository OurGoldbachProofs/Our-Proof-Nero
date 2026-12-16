import Mathlib

namespace Q484.Geometry
open Filter Topology
variable {G V : Type*} [AddCommGroup G] [TopologicalSpace G] [Zero V] [TopologicalSpace V]

theorem continuous_add_of_origin
    (tr : ∀ x : G, Continuous (fun y => x + y))
    (h : ContinuousAt (fun z : G × G => z.1 + z.2) 0) :
    Continuous (fun z : G × G => z.1 + z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,b⟩
  let shift : G × G → G × G := fun z => (-a + z.1,-b + z.2)
  have hs : Continuous shift := ((tr (-a)).comp continuous_fst).prodMk
    ((tr (-b)).comp continuous_snd)
  have eq : (fun z : G × G => z.1 + z.2) =
      (fun y => a+b+y) ∘ (fun z : G × G => z.1+z.2) ∘ shift := by
    funext z
    change _ = a+b+((-a+z.1)+(-b+z.2))
    abel
  have ho : ContinuousAt (fun z : G × G => z.1 + z.2) (shift (a,b)) := by
    have hz : shift (a,b) = 0 := by simp [shift]
    rwa [hz]
  rw [eq]
  exact (tr (a+b)).continuousAt.comp (ho.comp hs.continuousAt)

theorem continuous_add_of_local_law (t : G → V) (s : V → G) (F : V × V → V)
    (tr : ∀ x : G, Continuous (fun y => x + y))
    (ht : ContinuousAt t 0) (ht0 : t 0 = 0)
    (hs : ContinuousAt s 0) (hf : ContinuousAt F 0) (hf0 : F 0 = 0)
    (hst : ∀ᶠ x in 𝓝 (0 : G), s (t x) = x)
    (law : ∀ᶠ z in 𝓝 (0 : V × V), s (F z) = s z.1 + s z.2) :
    Continuous (fun z : G × G => z.1 + z.2) := by
  apply continuous_add_of_origin tr
  let T : G × G → V × V := fun z => (t z.1,t z.2)
  have h1 : Tendsto Prod.fst (𝓝 (0 : G × G)) (𝓝 0) := continuous_fst.tendsto _
  have h2 : Tendsto Prod.snd (𝓝 (0 : G × G)) (𝓝 0) := continuous_snd.tendsto _
  have htt : Tendsto t (𝓝 0) (𝓝 0) := by simpa only [ht0] using ht.tendsto
  have hT : Tendsto T (𝓝 0) (𝓝 0) := (htt.comp h1).prodMk_nhds (htt.comp h2)
  have hF : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [hf0] using hf.tendsto
  have hs0 : s 0 = 0 := by simpa only [ht0] using hst.self_of_nhds
  have hs' : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [hs0] using hs.tendsto
  have he : (s ∘ F ∘ T) =ᶠ[𝓝 0] (fun z : G × G => z.1 + z.2) := by
    filter_upwards [hT.eventually law, h1.eventually hst, h2.eventually hst] with z hz hx hy
    exact hz.trans (congrArg₂ (· + ·) hx hy)
  have hn := (hs'.comp (hF.comp hT)).congr' he
  simpa only [ContinuousAt, Prod.fst_zero, Prod.snd_zero, zero_add] using hn

end Q484.Geometry
