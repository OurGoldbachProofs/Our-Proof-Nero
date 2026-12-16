import Q484.JointCrystal.CurveBoxSigmaAtTranslate
import Q484.JointCrystal.CurveBoxShortChord
import Q484.JointCrystal.CurveBoxSigmaSlope
import Q484.JointCrystal.CurveBoxSigmaProduct

namespace Q484.JointCrystal.CurveBoxShort
open PowerSeries Q484.Signed Q484.HeightGrid
variable {K V : Type} [NormedField K] [CharZero K] [AddCommGroup V]
set_option maxHeartbeats 3600000

private theorem curveBoxZetaClear {U A B Z : PowerSeries K} 
    (hb : constantCoeff B = 1) (hz : constantCoeff Z ≠ 0)
    (h : A + U = X*U*(derivative Z*Z⁻¹-derivative B*B⁻¹-
      C (constantCoeff (derivative Z)/constantCoeff Z))) :
    X*U * (derivative Z * (X*B) - derivative (X*B) * Z -
        C (constantCoeff (derivative Z)/constantCoeff Z) * Z * (X*B)) =
      A * Z * (X*B) := by
  have hB := PowerSeries.inv_mul_cancel B (hb.symm ▸ one_ne_zero : constantCoeff B ≠ 0)
  have hZ := PowerSeries.inv_mul_cancel Z hz
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_X]
  linear_combination -(X*B*Z) * h - X^2*U*B*derivative Z*hZ + X^2*U*Z*derivative B*hB

theorem shiftSigmaZeta (D : CurveBoxShort K V) (x y : K)
    (B Z v r offset : PowerSeries K)
    (he : y^2 = 4*x^3 - D.g₂*x - D.g₃) (hv : D.X₀ = 1 + X^2*v)
    (hb : constantCoeff B = 1) (hdb : constantCoeff (derivative B) = 0)
    (hz : constantCoeff Z ≠ 0)
    (hc : sigmaCurv B = -(v+offset)*B^2) (hd : sigmaCurv Z = -(r+offset)*Z^2)
    (ch : (hParameter D.X₀ D.Y₀)^2*r*X^2 =
      (D.shiftA x y)^2*X^2 - (hParameter D.X₀ D.Y₀)^2*(C x*X^2+D.X₀)) :
    hParameter D.X₀ D.Y₀ *
      (derivative Z * (X*B) - derivative (X*B) * Z -
        C (constantCoeff (derivative Z)/constantCoeff Z) * Z * (X*B)) =
      D.shiftA x y * Z * (X*B) := by
  have hu : constantCoeff (D.X₀ * D.Y₀⁻¹) = 1 := by simp [D.hx,D.hy]
  have ha : constantCoeff (D.shiftA x y) = -1 := by simp [shiftA,hUnit]
  have dx : constantCoeff (derivative D.X₀) = 0 := by
    rw [hv]
    simp [pow_two,Derivation.leibniz,smul_eq_mul]
  have dy : constantCoeff (derivative D.Y₀) = 0 := by
    have h := congrArg (fun a : PowerSeries K => constantCoeff (derivative a)) D.ode
    simp [two_mul,Derivation.leibniz,smul_eq_mul,dx] at h
    linear_combination h / 2
  have du : constantCoeff (derivative (D.X₀*D.Y₀⁻¹)) = 0 := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_inv']
    simp [dx,dy]
  have da : constantCoeff (derivative (D.shiftA x y)) = 0 := by
    have h := congrArg (fun a : PowerSeries K => constantCoeff (derivative a))
      (curveBoxHUnit_identity x y D.X₀ D.Y₀)
    change constantCoeff (derivative (D.shiftA x y * (1-C x*hQInv D.X₀))) =
      constantCoeff (derivative (-(1-C y*hRInv D.Y₀))) at h
    simpa [hQInv,hRInv,pow_succ,Derivation.leibniz,smul_eq_mul] using h
  rw [hParameter,mul_assoc X D.X₀]
  apply curveBoxZetaClear hb hz
  refine curveBoxSigmaLog (x := x) (v := v) (r := r) hu ha du da ?_ ?_ ?_ ?_
  · simp [hdb,div_eq_mul_inv]
  · rw [map_sub,map_sub,derivative_C,curveBoxSigmaDLog hz hd,
      curveBoxSigmaDLog (by rw [hb]; exact one_ne_zero) hc]
    ring
  · obtain ⟨nq,nr,eq,dq,dr,hs⟩ :=
      curveBoxHParameter D.g₂ D.g₃ D.X₀ D.Y₀ D.hx D.hy D.curve D.ode
    have jet := curveBoxSigmaSlope x y D.g₂ D.g₃ _ _ _ (D.shiftA x y) he nq nr
      hQInv_zero eq dq dr hs (curveBoxHUnit_identity x y D.X₀ D.Y₀)
    have h := congrArg (fun a => a * D.X₀) jet
    rw [mul_right_comm,(hParameter_identities D.hx D.hy).2.1] at h
    rw [← mul_assoc X D.X₀]
    change _ = 2*(hParameter D.X₀ D.Y₀)^2*(1+X^2*v)
    rw [← hv]
    exact h
  · rw [← hv,← mul_assoc X D.X₀]
    exact ch

end Q484.JointCrystal.CurveBoxShort

namespace Q484.JointCrystal.CurveBoxShort
open Q484.Crystal Q484.HeightGrid Q484.Signed PowerSeries Filter Topology
set_option maxHeartbeats 3600000

variable {K V : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [AddCommGroup V]
    (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime] [alg : NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [ell : W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)

include alg ell h₁ h₃ ht hX hY in
theorem sigmaZeta (B : PowerSeries K) (a z : K) {M R : ℝ}
    (h₂ : W.a₂ = 0) (hg₂ : D.g₂ = -4 * W.a₄) (hg₃ : D.g₃ = -4 * W.a₆)
    (hv : D.X₀ = 1 + X^2*v) (hb : constantCoeff B = 1)
    (hdb : constantCoeff (derivative B) = 0) (hc : sigmaCurv B = -(v+C a)*B^2)
    (hσ : ∀ n, ‖coeff n (X*B)‖ ≤ M*R^n) (hR : 0 ≤ R)
    (hz : R*‖z‖ < 1) (hn : hValue (X*B) z ≠ 0)
    (hp : d.germPoint z ≠ 0)
    (curve : ∀ᶠ u in 𝓝[≠] (0 : K), affineCoords W (d.germPoint (z+u)) false =
      curveBoxSlope W (d.germPoint z) (d.germPoint u)^2 -
      affineCoords W (d.germPoint z) false - affineCoords W (d.germPoint u) false)
    (curv : ∀ᶠ u in 𝓝[≠] (0 : K), hValue (sigmaCurv (X*B)) (z+u) =
      -(affineCoords W (d.germPoint (z+u)) false + a) * (hValue (X*B) (z+u))^2)
    : let Z := curveBoxTaylorSeries (X*B) z
      hParameter D.X₀ D.Y₀ *
        (derivative Z * (X*B) - derivative (X*B) * Z -
          C (hValue (derivative (X*B)) z / hValue (X*B) z) * Z * (X*B)) =
        D.shiftA (affineCoords W (d.germPoint z) false) (2*affineCoords W (d.germPoint z) true) *
          Z * (X*B) := by
  obtain ⟨r,hd,ch⟩ := D.sigmaAtTranslate p d h₁ h₃ ht hX hY (X*B) a z hσ hR hz hn curve curv
  have he := curveBoxShortEqn W h₁ h₂ h₃ _ hp
  rw [← hg₂,← hg₃] at he
  have h := D.shiftSigmaZeta _ _ B _ v r (C a) he hv hb hdb
    (by rwa [curveBoxTaylorSeries_zero]) hc hd ch
  rw [curveBoxTaylorSeries_derivative,curveBoxTaylorSeries_zero,curveBoxTaylorSeries_zero] at h
  rw [← curveBoxTaylorSeries_derivative] at h
  exact h

end Q484.JointCrystal.CurveBoxShort
