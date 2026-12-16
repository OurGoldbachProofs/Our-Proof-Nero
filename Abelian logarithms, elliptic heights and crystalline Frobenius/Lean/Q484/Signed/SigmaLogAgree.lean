import Q484.Signed.SigmaInverse
import Q484.Signed.SigmaEllipticValues

namespace Q484.Signed
open Filter Topology PowerSeries

variable {K : Type*} [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] {E : WeierstrassCurve K} {v : PowerSeries K}

private def chartRatio : E.toAffine.Point → K
  | .zero => 0
  | .some x y _ => -x / y

theorem SigmaFormalChart.ratio_at {d : SigmaFormalChart E v} {z : K}
    {P : E.toAffine.Point} (h : d.atPoint z P) : chartRatio (E := E) P = d.parameter z := by
  obtain ⟨a,b,ha,_,hb,_,rfl⟩ := h
  rw [parameter, ha.1.tsum_eq]
  change -(a/b) / (-1/b) = a
  field_simp

theorem sigma_log_agree (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {G : Type*} [AddCommGroup G] (P : G → E.toAffine.Point)
    (d : SigmaFormalChart E v) (u w : G →+ K)
    (chart : ∀ A : G, ∀ᶠ n : ℕ in atTop,
      let B := p^n • A
      u B ≠ w B → d.atPoint (u B) (P B) ∧ d.atPoint (w B) (P B)) : u = w := by
  obtain ⟨_,_,_,_,_,_,_,_,r,hr,hi⟩ := d.inverse p
  have hn : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hp : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  ext A
  have ht (l : G →+ K) : Tendsto (fun n : ℕ => l (p^n • A)) atTop (𝓝 0) := by
    simpa only [map_nsmul,nsmul_eq_mul,Nat.cast_pow,zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).mul_const (l A)
  obtain ⟨n,hc,hu,hw⟩ := ((chart A).and (((ht u).eventually (Metric.ball_mem_nhds _ hr)).and
    ((ht w).eventually (Metric.ball_mem_nhds _ hr)))).exists
  have he : u (p^n • A) = w (p^n • A) := by
    by_contra hz
    obtain ⟨h₁,h₂⟩ := hc hz
    exact hz (hi hu hw ((SigmaFormalChart.ratio_at h₁).symm.trans (SigmaFormalChart.ratio_at h₂)))
  simp only [map_nsmul,nsmul_eq_mul,Nat.cast_pow] at he
  exact mul_left_cancel₀ (pow_ne_zero n hp) he

end Q484.Signed
