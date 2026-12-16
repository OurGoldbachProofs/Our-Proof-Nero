import Q484.Signed.BernardiChartPointK
import Q484.Signed.SigmaPointDisc
import Q484.Height.BernardiUpper

namespace Q484.Signed
open Q484.Height Q484.Mixed Filter Topology PowerSeries

variable (W : WeierstrassCurve.Affine ℤ)

set_option maxHeartbeats 1800000 in
theorem bernardi_source_global (p : ℕ) [Fact p.Prime] (hW : W.Δ ≠ 0)
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (loc : (W.map (Int.castRingHom ℚ)).Point →+ G)
    (U : AddSubgroup G) (hu : IsOpen (U : Set G))
    (l : G → ℚ_[p]) (hl : Tendsto l (𝓝 0) (𝓝 0))
    (z : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p])
    (hzEq : ∀ A, loc A ∈ U → z A = l (loc A))
    (hz : Tendsto z (comap loc (𝓝 0)) (𝓝 0))
    (localChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])))
    (chart : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 →
      ∃ b : ℚ_[p], b = ((bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2 : ℚ) : ℚ_[p]) ∧
        localChart.t (l (loc A))*b = -(bernardiX A : ℚ_[p]) ∧
        localChart.w (l (loc A))*b = -1)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]
    {v : PowerSeries K} (d : SigmaFormalChart ((bernardiCurve W).map (algebraMap ℚ K)) v)
    (f : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (g : Kˣ →* Multiplicative K)
    (hf : NormalizedLog p (RingHom.id ℚ_[p]) f) (hg : NormalizedLog p (RingHom.id K) g)
    {P : PowerSeries ℚ_[p]}
    (dp : SigmaFormalChart ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])) P)
    {h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p]}
    (hh : BernardiNormalized (bernardiHeight (bernardiLogValue f) bernardiX
      (fun B => bernardiSum P (z B))) h) :
    let u := (algebraMap ℚ_[p] K).toAddMonoidHom.comp z
    (∀ B, B ≠ 0 → sigmaPointX (bernardiShortPoint W hW K B) = (bernardiX B : K)) ∧
    Tendsto u (comap loc (𝓝 0)) (𝓝 0) ∧
    BernardiNormalized (bernardiHeight (bernardiUpperLog g) bernardiX
      (fun B => bernardiSum v (u B))) (fun B => algebraMap ℚ_[p] K (h B)) ∧
    (∀ᶠ B in comap loc (𝓝 0), B ≠ 0 → u B ≠ 0 ∧
      d.atPoint (u B) (bernardiShortPoint W hW K B)) := by
  intro u
  refine ⟨?_,?_,?_,?_⟩
  · intro B hn
    cases B with
    | zero => exact (hn rfl).elim
    | some x y hp => rfl
  · have ht : Tendsto (algebraMap ℚ_[p] K) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_algebraMap ℚ_[p] K).tendsto 0
    exact ht.comp hz
  · have he : ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])).map (algebraMap ℚ_[p] K) =
        (bernardiCurve W).map (algebraMap ℚ K) := by
      simp [WeierstrassCurve.Affine.map, WeierstrassCurve.map, map_ratCast]
    have hd : Nonempty (SigmaFormalChart ((bernardiCurve W).map (algebraMap ℚ K))
        (PowerSeries.map (algebraMap ℚ_[p] K) P)) := by
      rw [← he]
      exact ⟨bernardiChartMap (algebraMap ℚ_[p] K) dp⟩
    have eq := (sigma_formal_chart_unique ((bernardiCurve W).map (algebraMap ℚ K))
      (by simp [bernardiCurve,WeierstrassCurve.map])
      (by simp [bernardiCurve,WeierstrassCurve.map])).unique (show Nonempty
        (SigmaFormalChart ((bernardiCurve W).map (algebraMap ℚ K)) v) from ⟨d⟩) hd
    rw [eq]
    exact bernardi_upper p K f g hf hg loc z hz dp
      (by simp [bernardiCurve,WeierstrassCurve.map])
      (by simp [bernardiCurve,WeierstrassCurve.map]) bernardiX hh
  · have ht : Tendsto loc (comap loc (𝓝 0)) (𝓝 0) := tendsto_comap
    filter_upwards [bernardi_chart_atPoint_K W p hW loc l hl localChart K d chart,
      ht (hu.mem_nhds U.zero_mem)] with B hc hb hn
    have e : u B = algebraMap ℚ_[p] K (l (loc B)) := congrArg (algebraMap ℚ_[p] K) (hzEq B hb)
    rw [e]
    exact ⟨(map_ne_zero (algebraMap ℚ_[p] K)).mpr (hc hn).1,
      (hc hn).2⟩

end Q484.Signed
