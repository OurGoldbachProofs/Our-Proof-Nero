import Q484.Height.BernardiChartMap
import Q484.Height.BernardiSeriesMap
import Q484.Height.BernardiDisc

namespace Q484.Signed
open Filter PowerSeries Q484.Height

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    [CharZero K] (M : IntermediateField ℚ_[p] K)

theorem cm_sum_field_series [FiniteDimensional ℚ_[p] M] (u : PowerSeries K)
    (hu : ∀ n, coeff n u ∈ M) {z : K} (hz : z ∈ M) :
    (∑' n : ℕ, coeff n u * z^n) ∈ M := by
  by_cases hs : Summable (fun n : ℕ => coeff n u * z^n)
  · have : FiniteDimensional ℚ_[p] M.toSubalgebra.toSubmodule := inferInstanceAs
      (FiniteDimensional ℚ_[p] M)
    apply M.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional.mem_of_tendsto hs.hasSum
    exact Eventually.of_forall fun t => M.sum_mem fun n _ =>
      M.mul_mem (hu n) (M.toSubalgebra.pow_mem hz n)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact M.zero_mem

set_option maxHeartbeats 1200000 in
theorem cm_chart_coeff_field {E : WeierstrassCurve K} {v : PowerSeries K}
    (d : SigmaFormalChart E v) (h2 : E.a₂ ∈ M) (h4 : E.a₄ ∈ M) (h6 : E.a₆ ∈ M) :
    ∀ n, coeff n (bernardiSeries v) ∈ M := by
  letI : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  letI : IsUltrametricDist M := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  let W : WeierstrassCurve M := ⟨0,⟨E.a₂,h2⟩,0,⟨E.a₄,h4⟩,⟨E.a₆,h6⟩⟩
  let f : M →+* K := M.val.toRingHom
  obtain ⟨u,⟨e⟩⟩ := sigma_formal_chart_exists W rfl rfl
  let d' : SigmaFormalChart (W.map f) v :=
    ⟨d.t,d.w,d.zero_t,d.zero_w,d.tangent,d.equation,d.coordinate⟩
  have eq := (sigma_formal_chart_unique (W.map f) (map_zero f) (map_zero f)).unique
    (show Nonempty (SigmaFormalChart (W.map f) v) from ⟨d'⟩)
    (show Nonempty (SigmaFormalChart (W.map f) (PowerSeries.map f u)) from ⟨bernardiChartMap f e⟩)
  intro n
  rw [eq, ← bernardiSeries_map, coeff_map]
  exact (coeff n (bernardiSeries u)).property

theorem cm_sum_field [FiniteDimensional ℚ_[p] M] {E : WeierstrassCurve K}
    {v : PowerSeries K} (d : SigmaFormalChart E v)
    (h2 : E.a₂ ∈ M) (h4 : E.a₄ ∈ M) (h6 : E.a₆ ∈ M) {z : K} (hz : z ∈ M) :
    bernardiSum v z ∈ M ∧
    (∑' n : ℕ, coeff n (derivative (bernardiSeries v)) * z^n) ∈ M ∧
    (∑' n : ℕ, coeff n (derivative (bernardiSeries v)) * z^n) / bernardiSum v z -
      (E.a₂ / 3)*z ∈ M := by
  have h := cm_chart_coeff_field M d h2 h4 h6
  have hs : bernardiSum v z ∈ M := cm_sum_field_series M _ h hz
  have hd := cm_sum_field_series M (derivative (bernardiSeries v)) (fun n => by
    rw [coeff_derivative]
    exact M.mul_mem (h _) (M.add_mem (M.natCast_mem n) M.one_mem)) hz
  exact ⟨hs,hd,M.sub_mem (M.div_mem hd hs) (M.mul_mem (M.div_mem h2 (by simpa using M.natCast_mem 3)) hz)⟩

end Q484.Signed


