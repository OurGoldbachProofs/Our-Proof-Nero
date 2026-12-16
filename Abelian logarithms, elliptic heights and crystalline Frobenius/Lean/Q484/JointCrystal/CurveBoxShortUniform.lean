import Q484.JointCrystal.CurveBoxShortChart
import Q484.JointCrystal.CurveBoxShortChord
import Q484.JointCrystal.CurveBoxShortBound

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.HeightGrid Q484.Signed WeierstrassCurve.Affine PowerSeries
set_option maxHeartbeats 3000000

theorem curveBoxShortUniform {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [DecidableEq K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (N : ℕ), 0 < N → ‖(N : K)‖ = 1 →
      Nat.card {P : W.Point // N • P = 0} = N^2 →
      ∀ (b : W.Point → K),
      (∀ P Q : W.Point, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
        affineCoords W P false ≠ affineCoords W Q false →
        b (P+Q) = b P + b Q - (affineCoords W P true - affineCoords W Q true) /
          (affineCoords W P false - affineCoords W Q false)) →
      ∃ D : CurveBoxShort K (killedBy N W.Point),
        D.x = (fun u => affineCoords W u.val false) ∧
        D.y = (fun u => 2*affineCoords W u.val true) ∧
        D.b = (fun u => b u.val) ∧
        D.m = (fun u v => (affineCoords W u.val true - affineCoords W v.val true) /
          (affineCoords W u.val false - affineCoords W v.val false)) ∧
        hParameter D.X₀ D.Y₀ = d.t ∧ D.X₀*d.w = X^2*d.t ∧ D.Y₀*d.w = X^3 ∧ D.B = B := by
  obtain ⟨B₀,hB₀,build⟩ := curveBoxShortChartUniform p d (-4*W.a₄) (-4*W.a₆) h₂
    (by ring) (by ring)
  let B := max 1 ‖(2 : K)⁻¹‖
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨max B₀ B,hB₀.trans (le_max_left _ _),?_⟩
  intro N hn hnorm card b add
  have nz (u : killedBy N W.Point) (hu : u ≠ 0) : u.val ≠ 0 :=
    fun e => hu (Subtype.ext e)
  refine build (V := killedBy N W.Point) (fun u => affineCoords W u.val false)
    (fun u => 2*affineCoords W u.val true) (fun u => b u.val)
    (fun u v => (affineCoords W u.val true - affineCoords W v.val true) /
      (affineCoords W u.val false - affineCoords W v.val false)) B
    (fun u hu => curveBoxShortEqn W h₁ h₂ h₃ _ (nz u hu)) ?_ hB (le_max_right _ _) ?_
  · intro u v hu hv ne op
    obtain ⟨h,m,x,y⟩ := curveBoxShortChord W h₁ h₂ h₃ u.val v.val (nz u hu) (nz v hv)
      (fun e => ne (Subtype.ext e)) (fun e => op (Subtype.ext e))
    exact ⟨h,m,x,y,add _ _ u.property v.property (nz u hu) (nz v hv) h⟩
  · intro u hu
    obtain ⟨h,k,l⟩ := curveBoxShortBound W h₁ h₂ h₃ ha hb N hn hnorm card b add
      u.val u.property (nz u hu)
    exact ⟨h.trans hB,k.trans hB,l.trans hB⟩

end Q484.JointCrystal

