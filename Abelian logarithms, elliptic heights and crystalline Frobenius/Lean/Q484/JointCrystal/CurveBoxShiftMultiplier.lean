import Q484.JointCrystal.CurveBoxShiftRigid
import Q484.JointCrystal.CurveBoxShiftEvaluate
import Q484.JointCrystal.CurveBoxShortGerm
import Q484.JointCrystal.CurveBoxMarkedGerm

namespace Q484.JointCrystal.CurveBoxShort
open Q484.Crystal Q484.HeightGrid Q484.Signed PowerSeries Filter Topology
set_option maxHeartbeats 2500000

variable {K V : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [AddCommGroup V]
    (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime] [alg : NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [ell : W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)

include alg ell h₁ h₂ h₃ ht hX hY in
theorem shiftMultiplier {t : K} (hu : D.B*‖t‖ < 1) (hu₀ : t ≠ 0)
    (hq : d.germPoint t ≠ 0)
    (hqx : affineCoords W (d.germPoint t) false = hValue d.t t / hValue d.w t)
    (hqy : affineCoords W (d.germPoint t) true = -1 / hValue d.w t)
    (P U : W.Point) (hp : P ≠ 0) (hn : U ≠ 0)
    (pu : affineCoords W P false ≠ affineCoords W U false)
    (pq : affineCoords W P false ≠ affineCoords W (d.germPoint t) false)
    (uq : affineCoords W U false ≠ affineCoords W (d.germPoint t) false)
    (sep : affineCoords W P false ≠ affineCoords W (U+d.germPoint t) false)
    (sum : affineCoords W (P+U) false ≠ affineCoords W (d.germPoint t) false)
    (hbound : ‖affineCoords W (P+U) false‖ ≤ D.B ∧ ‖2*affineCoords W (P+U) true‖ ≤ D.B)
    (c : W.Point → K) (frame : CurveBoxRegularFrame U (d.germPoint t) (hValue d.t t) d.germPoint c) :
    c P * hValue (D.shiftFactor (affineCoords W (P+U) false) (2*affineCoords W (P+U) true)
      (curveBoxSlope W P U)) t = 1 := by
  obtain ⟨nt,nx,ny,tx,ty⟩ := D.shortGerm p d h₁ h₃ ht hX hY
  rw [D.shiftEvaluatePoint d ht hX hY hu hu₀ (d.germPoint t) hqx hqy P U hbound sum]
  exact curveBoxShiftRigid W h₁ h₂ h₃ d.germPoint nt nx ny tx ty P U (d.germPoint t)
    hp hn hq pu pq uq sep sum c _ ((D.shortEvaluate d ht hX hY hu).2.2 hu₀) frame

end Q484.JointCrystal.CurveBoxShort
