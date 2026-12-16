import Q484.Rank.ExpSubgroup
import Q484.Rank.GlobalExpLog
import Q484.Geometry.LocalInverse
import Q484.Geometry.InverseCoordinates

namespace Q484.Rank
open Filter Topology Q484.Geometry

theorem log_of_local_exp {G V K : Type*} [AddCommGroup G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalAddGroup G] [NontriviallyNormedField K]
    [NormedAddCommGroup V] [NormedSpace K V] [CompleteSpace V] [IsUltrametricDist V]
    [Module ℚ V]
    (c : G → V) (exp : V → G)
    (hc : ContinuousAt c 0) (h0 : c 0 = 0) (hi : ∃ U ∈ 𝓝 (0 : G), Set.InjOn c U)
    (he : ContinuousAt exp 0) (he0 : exp 0 = 0)
    (hec : ∀ᶠ v in 𝓝 0, ContinuousAt exp v)
    (hadd : ∀ᶠ z in 𝓝 (0 : V × V), exp (z.1+z.2) = exp z.1 + exp z.2)
    (ha : AnalyticAt K (c ∘ exp) 0)
    (hd : HasFDerivAt (c ∘ exp) (ContinuousLinearMap.id K V) 0) :
    ∃ (L : G →+ V) (H : AddSubgroup G) (d : V → G),
      Continuous L ∧ IsOpen (H : Set G) ∧ (∀ x ∈ H, exp (L x) = x) ∧
      IsOpen (L '' (H : Set G)) ∧ (∀ x ∈ H, d (c x) = x) ∧
      ContinuousOn exp (L '' (H : Set G)) ∧ AnalyticOnNhd K (L ∘ d) (c '' (H : Set G)) ∧
      AnalyticOnNhd K (c ∘ exp) (L '' (H : Set G)) := by
  have hs := ha.hasStrictFDerivAt
  rw [hd.fderiv] at hs
  have hz : (c ∘ exp) 0 = 0 := by simp [he0,h0]
  obtain ⟨w,hw,hw0,hwr,hwl,hwa⟩ := inverse_coordinates hz hs
  have hwa' := hwa ha
  obtain ⟨_,_,hinv,_⟩ := chart_inverse_of_composite exp c w he he0 hc h0 hi hw hw0 hwr
  let t := w ∘ c
  have ht : ContinuousAt t 0 := ContinuousAt.comp (by rw [h0]; exact hw) hc
  have ht0 : t 0 = 0 := by simp [t,h0,hw0]
  have hnear : ∀ᶠ v in 𝓝 0, AnalyticAt K (c ∘ exp) v ∧
      AnalyticAt K w (c (exp v)) ∧ ContinuousAt exp v := by
    have hcw : Tendsto (c ∘ exp) (𝓝 0) (𝓝 0) := by
      simpa only [hz] using ha.continuousAt.tendsto
    exact ha.eventually_analyticAt.and ((hcw.eventually hwa'.eventually_analyticAt).and hec)
  obtain ⟨H,ho,B,hB,hsub,him,hl,hplus⟩ :=
    expSubgroup exp t he he0 hadd ht ht0 hinv hwl _ hnear
  obtain ⟨L,hL,heq⟩ := globalExpLog H ho t hplus ht
  have hLH : L '' (H : Set G) = B := (Set.image_congr (show Set.EqOn L t (H : Set G)
    from fun x hx => heq x hx)).trans him
  have hex (x : G) (hx : x ∈ H) : exp (L x) = x := by rw [heq x hx, hl x hx]
  refine ⟨L,H,exp ∘ w,hL,ho,hex,hLH.symm ▸ hB,hl,?_,?_,?_⟩
  · rw [hLH]
    exact fun v hv => (hsub hv).2.2.continuousWithinAt
  · rintro _ ⟨x,hx,rfl⟩
    have hwx : AnalyticAt K w (c x) := by
      have hv := (hsub (show L x ∈ B by rw [← hLH]; exact ⟨x,hx,rfl⟩)).2.1
      rwa [hex x hx] at hv
    apply hwx.congr
    have hmem : w (c x) ∈ B := by rw [← him]; exact ⟨x,hx,rfl⟩
    filter_upwards [hwx.continuousAt.preimage_mem_nhds (hB.mem_nhds hmem)] with v hv
    obtain ⟨z,hz',hzv⟩ := (show w v ∈ L '' (H : Set G) by rw [hLH]; exact hv)
    change w v = L (exp (w v))
    rw [← hzv, hex z hz']
  · rw [hLH]
    exact fun v hv => (hsub hv).1

end Q484.Rank
