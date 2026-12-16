import Q484.JointCrystal.CurveBoxActualChart
import Q484.JointCrystal.CurveBoxMarkedOutside
import Q484.JointCrystal.CurveBoxRegularFrame

namespace Q484.JointCrystal.CurveBoxShort
open Q484.Crystal Q484.Height Q484.HeightGrid Q484.Signed PowerSeries Filter Topology
set_option maxHeartbeats 3400000

theorem regularMultiplier {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v) {N : ℕ}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (D : CurveBoxShort K (killedBy N W.Point))
    (hx : D.x = fun u => affineCoords W u.val false)
    (hy : D.y = fun u => 2*affineCoords W u.val true)
    (hm : D.m = fun u v => curveBoxSlope W u.val v.val)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)
    {u : K} (hu : D.B*‖u‖ < 1) (hu₀ : u ≠ 0) (Q : W.Point) (hq : Q ≠ 0)
    (hqx : affineCoords W Q false = hValue d.t u / hValue d.w u)
    (hqy : affineCoords W Q true = -1 / hValue d.w u)
    (P U : killedBy N W.Point) (hp : P ≠ 0) (hn : U ≠ 0) (ne : P ≠ U) (neg : P ≠ -U)
    (c : W.Point → K) (frame : CurveBoxRegularFrame U.val Q (hValue d.t u) d.germPoint c) :
    c P.val = D.multiplier u P U := by
  obtain ⟨⟨e,law⟩,f,g,hg,hf,reg⟩ := frame
  have hQ := D.markedOutside d hx ht hX hY hu hu₀ Q hq hqx
  have hP : N • P.val = 0 := P.property
  have p0 : P.val ≠ 0 := fun e => hp (Subtype.ext e)
  have u0 : U.val ≠ 0 := fun e => hn (Subtype.ext e)
  have du := (trace_slope_coordinate W U.val P.val u0 p0
    (fun e => ne (Subtype.ext e)) (fun e => neg (Subtype.ext e))).symm
  have dq := trace_slope_coordinate W P.val Q p0 hq
    (fun e => hQ (e.symm ▸ hP)) (by intro e; apply hQ; rw [e,smul_neg,hP,neg_zero])
  refine D.actualChart p d h₁ h₂ h₃ hx hy hm ht hX hY hu hu₀ Q hqx hqy hQ P U hp hn ne neg
    c e (law.read h₁ h₃ P.val p0 du dq) ?_ f g hg hf reg
  obtain ⟨nt,nx,_,tx,_⟩ := D.shortGerm p d h₁ h₃ ht hX hY
  filter_upwards [nt,curveBoxSlopeAvoid W d.germPoint nx tx U.val,
    curveBoxSlopeAvoid W d.germPoint nx tx Q] with t h a b
  exact law.read h₁ h₃ _ h a b

end Q484.JointCrystal.CurveBoxShort
