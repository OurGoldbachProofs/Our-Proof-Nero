import Q484.Signed.BernardiChartPoint
import Q484.Signed.SigmaChartBaseChange

namespace Q484.Signed
open Q484.Height Filter Topology PowerSeries WeierstrassCurve.Affine

variable (W : WeierstrassCurve.Affine ℤ)

set_option maxHeartbeats 1000000 in
theorem bernardi_chart_atPoint_K (p : ℕ) [Fact p.Prime] (hW : W.Δ ≠ 0)
    {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (loc : (W.map (Int.castRingHom ℚ)).Point →+ G)
    (l : G → ℚ_[p]) (hl : Tendsto l (𝓝 0) (𝓝 0))
    (localChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])))
    (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] {v : PowerSeries K} (d : SigmaFormalChart ((bernardiCurve W).map (algebraMap ℚ K)) v)
    (chart : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 →
      ∃ b : ℚ_[p], b = ((bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2 : ℚ) : ℚ_[p]) ∧
        localChart.t (l (loc A))*b = -(bernardiX A : ℚ_[p]) ∧
        localChart.w (l (loc A))*b = -1) :
    ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 → l (loc A) ≠ 0 ∧
      d.atPoint (algebraMap ℚ_[p] K (l (loc A))) (bernardiShortPoint W hW K A) := by
  obtain ⟨u,⟨e⟩⟩ := bernardi_chart_exists W
  have he : ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])).map (algebraMap ℚ_[p] K) =
      (bernardiCurve W).map (algebraMap ℚ K) := by
    simp [WeierstrassCurve.Affine.map, WeierstrassCurve.map, map_ratCast]
  filter_upwards [bernardi_chart_atPoint W p hW loc l hl localChart e chart] with A hc hn
  obtain ⟨nz,h⟩ := hc hn
  refine ⟨nz,?_⟩
  cases A with
  | zero => exact (hn rfl).elim
  | some x y hp =>
    simp only [bernardiShortPoint] at h ⊢
    exact sigma_chart_base_change_coords K (bernardiChartMap (algebraMap ℚ ℚ_[p]) e) d he h
      (map_ratCast _ _) (map_ratCast _ _)

end Q484.Signed

