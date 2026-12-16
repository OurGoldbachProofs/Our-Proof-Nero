import Q484.JointCrystal.CurveBoxShortUniform
import Q484.JointCrystal.CurveBoxSlopeCoordinate
import Q484.JointCrystal.CurveBoxOutside

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.HeightGrid Q484.Signed PowerSeries
set_option maxHeartbeats 3000000

theorem curveBoxShortActual {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [DecidableEq K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (N : ℕ), 0 < N → ‖(N : K)‖ = 1 →
      Nat.card {P : W.Point // N • P = 0} = N^2 →
      Nat.card {P : W.Point // (2*N) • P = 0} = (2*N)^2 →
      ∃ D : CurveBoxShort K (killedBy N W.Point),
        D.x = (fun u => affineCoords W u.val false) ∧
        D.y = (fun u => 2*affineCoords W u.val true) ∧
        D.m = (fun u v => curveBoxSlope W u.val v.val) ∧
        hParameter D.X₀ D.Y₀ = d.t ∧ D.X₀*d.w = X^2*d.t ∧ D.Y₀*d.w = X^3 ∧ D.B = B := by
  obtain ⟨B,hB,build⟩ := curveBoxShortUniform p W d h₁ h₂ h₃ ha hb
  refine ⟨B,hB,?_⟩
  intro N hn hu card twice
  obtain ⟨R,hR⟩ := curveBoxOutside N hn card twice
  obtain ⟨b,add⟩ := curveBoxSlopeCoordinate W h₁ h₂ h₃ N hn card R hR
  obtain ⟨D,x,y,_,m,rest⟩ := build N hn hu card b add
  exact ⟨D,x,y,m,rest⟩

end Q484.JointCrystal
