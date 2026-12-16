import Q484.JointCrystal.CurveBoxSectionChart
import Q484.JointCrystal.CurveBoxShortGerm
import Q484.JointCrystal.CurveBoxActualMultiplier

namespace Q484.JointCrystal.CurveBoxShort
open Q484.Crystal Q484.Height Q484.HeightGrid Q484.Signed PowerSeries Filter Topology
open MvPolynomial
set_option maxHeartbeats 3200000

theorem actualChart {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v) {N : ℕ}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (D : CurveBoxShort K (killedBy N W.Point))
    (hx : D.x = fun u => affineCoords W u.val false)
    (hy : D.y = fun u => 2*affineCoords W u.val true)
    (hm : D.m = fun u v => curveBoxSlope W u.val v.val)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = PowerSeries.X^2*d.t)
    (hY : D.Y₀*d.w = PowerSeries.X^3)
    {u : K} (hu : D.B*‖u‖ < 1) (hu₀ : u ≠ 0) (Q : W.Point)
    (hqx : affineCoords W Q false = hValue d.t u / hValue d.w u)
    (hqy : affineCoords W Q true = -1 / hValue d.w u) (hQ : N • Q ≠ 0)
    (P U : killedBy N W.Point) (hp : P ≠ 0) (hn : U ≠ 0) (ne : P ≠ U) (neg : P ≠ -U)
    (c : W.Point → K) (e : CurveBoxSectionIso U.val Q)
    (ev : curveBoxSectionAt U.val Q e P.val (c P.val))
    (evt : ∀ᶠ t in 𝓝[≠] (0 : K), curveBoxSectionAt U.val Q e (d.germPoint t) (c (d.germPoint t)))
    (f g : MvPolynomial Bool K) (hg : MvPolynomial.eval 0 g ≠ 0)
    (hf : MvPolynomial.eval 0 f = MvPolynomial.eval 0 g)
    (reg : ∀ᶠ t in 𝓝[≠] (0 : K),
      let s := -2 * affineCoords W (d.germPoint t) false / (2 * affineCoords W (d.germPoint t) true)
      let w := -2 * (2 * affineCoords W (d.germPoint t) true)⁻¹
      hValue d.t u * c (d.germPoint t) * MvPolynomial.eval (curveBoxOriginPair s w) g =
        s * MvPolynomial.eval (curveBoxOriginPair s w) f) :
    c P.val = D.multiplier u P U := by
  obtain ⟨nt,nx,ny,tx,ty⟩ := D.shortGerm p d h₁ h₃ ht hX hY
  have nz := (D.shortEvaluate d ht hX hY hu).2.2 hu₀
  rw [D.actualMultiplier d hx hy hm ht hX hY hu Q hqx hqy P U]
  exact curveBoxSectionChart W h₁ h₂ h₃ d.germPoint nt nx ny tx ty N P.val U.val Q
    P.property U.property hQ (fun e => hp (Subtype.ext e)) (fun e => hn (Subtype.ext e))
    (fun e => ne (Subtype.ext e)) (fun e => neg (Subtype.ext e))
    c _ nz e ev evt f g hg hf reg

end Q484.JointCrystal.CurveBoxShort
