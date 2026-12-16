import Q484.Signed.SigmaGermPoint
import Q484.HeightGrid.HValue

namespace Q484.JointCrystal
open Q484.Crystal Q484.Signed Q484.HeightGrid Filter Topology

theorem curveBoxMarkedGerm {K : Type} [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    ∀ᶠ u : K in 𝓝[≠] 0, d.germPoint u ≠ 0 ∧
      affineCoords W (d.germPoint u) false = hValue d.t u / hValue d.w u ∧
      affineCoords W (d.germPoint u) true = -1 / hValue d.w u := by
  filter_upwards [(d.germPoint_eventually p h₁ h₃).filter_mono nhdsWithin_le_nhds,
    show ∀ᶠ u : K in 𝓝[≠] 0, u ≠ 0 from self_mem_nhdsWithin] with u hp hn
  obtain ⟨a,b,ha,hb,_,hns,he⟩ := hp hn
  have ea : hValue d.t u = a := ha.1.tsum_eq
  have eb : hValue d.w u = b := hb.1.tsum_eq
  rw [he,ea,eb]
  exact ⟨(by intro h; cases h),rfl,rfl⟩

end Q484.JointCrystal

