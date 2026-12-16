import Q484.JointCrystal.CurveBoxSigmaVerticalChart
import Q484.JointCrystal.CurveBoxSigmaNeighborhood

namespace Q484.JointCrystal.CurveBoxShort
open Q484.HeightGrid Q484.Signed Q484.Crystal PowerSeries Filter Topology

set_option maxHeartbeats 1800000
variable {K V : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [CharZero K] [IsUltrametricDist K] [DecidableEq K] [AddCommGroup V]

private theorem sigmaNearBound (a b u t : K)
    (ha : ‖a-u‖ ≤ 1) (hb : ‖b+u‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    ‖(t-a)-b‖ ≤ 1 := by
  rw [show (t-a)-b = t + (-((a-u)+(b+u))) by abel]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht ?_)
  rw [norm_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

theorem sigmaNear (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] {W : WeierstrassCurve K} [W.IsElliptic] {v : PowerSeries K}
    (d : SigmaFormalChart W v) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)
    {B : PowerSeries K} {A R : ℝ}
    (h0 : constantCoeff B = 1) (hd : constantCoeff (derivative B) = 0)
    (hP : ∀ n, ‖coeff n (X*B)‖ ≤ A*R^n) (hR : 0 ≤ R) :
    ∀ᶠ z : K in 𝓝[≠] 0, 1 < ‖affineCoords W.toAffine (d.germPoint z) false‖ ∧
      ∀ t : K, ‖t‖ ≤ 1 →
        ‖(t - hValue (derivative (X*B)) z / hValue (X*B) z) -
          affineCoords W.toAffine (d.germPoint z) true /
          affineCoords W.toAffine (d.germPoint z) false‖ ≤ 1 := by
  obtain ⟨_,nx,_,tx,_⟩ := D.shortGerm p d h₁ h₃ ht hX hY
  have small := tx.norm
  rw [norm_zero] at small
  filter_upwards [nx,small.eventually (gt_mem_nhds zero_lt_one),
    curveBoxSigmaVertical h0 hd hP hR,
    D.sigmaVerticalChart p d h₁ h₃ ht hX hY (D.sigmaCoordinate d hX)] with z hz hx ha hb
  refine ⟨?_,fun t ht' => sigmaNearBound _ _ _ t ha hb ht'⟩
  change ‖(affineCoords W.toAffine (d.germPoint z) false)⁻¹‖ < 1 at hx
  rw [norm_inv] at hx
  exact (inv_lt_one₀ (norm_pos_iff.mpr hz)).mp hx

end Q484.JointCrystal.CurveBoxShort
