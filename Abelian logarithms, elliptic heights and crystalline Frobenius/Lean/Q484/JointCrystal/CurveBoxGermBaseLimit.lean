import Q484.Signed.SigmaInverse
import Q484.HeightGrid.HValue

namespace Q484.JointCrystal
open Q484.Signed Q484.HeightGrid PowerSeries Filter Topology

theorem curveBoxGermBaseLimit {K : Type*} [NontriviallyNormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve K} {v : PowerSeries K} (d : SigmaFormalChart W v) :
    Tendsto (fun z => hValue d.t z / z) (𝓝[≠] 0) (𝓝 1) := by
  obtain ⟨_,hd,hz,_⟩ := d.inverse p
  rw [hasDerivAt_iff_tendsto_slope] at hd
  apply hd.congr'
  filter_upwards with z
  change (z - 0)⁻¹ • (d.parameter z - d.parameter 0) = d.parameter z / z
  rw [hz,sub_zero,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm]

end Q484.JointCrystal

