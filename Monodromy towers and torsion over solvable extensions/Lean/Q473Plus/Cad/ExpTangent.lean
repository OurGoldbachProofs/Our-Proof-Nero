import Q473Plus.Cad.PadicPowers
import Q473Plus.Cad.TangentSpace

open Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {A G : Type*} [NormedRing A]
  [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

theorem exp_tangent (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ)
    (he : IsEmbedding (fun g => (ρ g : A))) (H : Subgroup G) (X : A)
    (hm : ∀ᶠ t in 𝓝 (0 : ℚ_[p]), exp (t • X) ∈ (fun g => (ρ g : A)) '' (H : Set G)) :
    groupTangent ℚ_[p] ρ H X := by
  classical
  let c := fun t : ℚ_[p] => Function.invFun (fun g => (ρ g : A)) (exp (t • X))
  have hv (t : ℚ_[p]) (ht : exp (t • X) ∈ (fun g => (ρ g : A)) '' (H : Set G)) :
      c t ∈ H ∧ (ρ (c t) : A) = exp (t • X) := by
    obtain ⟨g, hg, heq⟩ := ht
    have hcg : c t = g := by
      unfold c
      rw [← heq]
      exact Function.leftInverse_invFun he.injective g
    exact ⟨hcg.symm ▸ hg, by rw [hcg]; exact heq⟩
  have h0 : c 0 = 1 := he.injective (by simpa using (hv 0 hm.self_of_nhds).2)
  have hd : HasDerivAt (fun t => (ρ (c t) : A)) X (0 : ℚ_[p]) := by
    have hs : HasDerivAt (fun t : ℚ_[p] => t • X) X 0 := by
      simpa using (hasDerivAt_id' (0 : ℚ_[p])).smul_const X
    have hf : HasFDerivAt exp (1 : A →L[ℚ_[p]] A) ((0 : ℚ_[p]) • X) := by
      simpa using hasFDerivAt_exp_zero_of_radius_pos hr
    exact (hf.comp_hasDerivAt 0 hs).congr_of_eventuallyEq (hm.mono fun t ht => (hv t ht).2)
  exact ⟨c, h0, he.continuousAt_iff.mpr hd.continuousAt,
    hm.mono fun t ht => (hv t ht).1, hd⟩

theorem small_logs_tangent (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ)
    (he : IsEmbedding (fun g => (ρ g : A))) (H : Subgroup G) (hc : IsCompact (H : Set G)) :
    ∀ᶠ g in 𝓝 (1 : G), g ∈ H → matrixLog hr (ρ g : A) ∈ curveSpace ℚ_[p] ρ H := by
  have hc' : Tendsto (fun g => (ρ g : A)) (𝓝 1) (𝓝 1) := by
    simpa using he.continuous.tendsto 1
  filter_upwards [hc'.eventually (exp_matrixLog hr),
    ((matrixLog_tendsto hr).comp hc').eventually
      (Metric.eball_mem_nhds (0 : A) hr)] with g hg hsmall
  intro h
  apply exp_tangent hr ρ he H
  apply padic_exp_powers hsmall _ (hc.image he.continuous).isClosed
  intro n
  exact ⟨g ^ n, H.pow_mem h n, by simp [hg]⟩

end Q473Plus.Cad
