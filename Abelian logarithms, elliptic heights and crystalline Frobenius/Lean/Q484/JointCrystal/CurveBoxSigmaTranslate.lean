import Q484.JointCrystal.CurveBoxShort
import Q484.Signed.SigmaGermPoint
import Q484.Signed.SigmaPointValue
import Q484.Signed.SigmaBernardiSeries
import Q484.HeightGrid.HValue

namespace Q484.JointCrystal.CurveBoxShort
open PowerSeries Q484.HeightGrid Q484.Signed Q484.Crystal Filter Topology
set_option maxHeartbeats 2600000

variable {K V : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [AddCommGroup V]
    (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime] [alg : NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve K} [ell : W.IsElliptic] {v : PowerSeries K}
    (d : SigmaFormalChart W v) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (hv : D.X₀ = 1 + X^2*v)

include alg ell h₁ h₃ hv in
theorem sigmaTranslate (B offset : PowerSeries K)
    (hc : sigmaCurv B = -(v+offset)*B^2)
    {A R C₀ S : ℝ} (hσ : ∀ n, ‖coeff n (X*B)‖ ≤ A*R^n) (hR : 0 ≤ R)
    (ho : ∀ n, ‖coeff n offset‖ ≤ C₀*S^n) (hS : 0 ≤ S) :
    ∀ᶠ w : K in 𝓝[≠] 0, hValue (sigmaCurv (X*B)) w =
      -(affineCoords W.toAffine (d.germPoint w) false + hValue offset w)*(hValue (X*B) w)^2 := by
  have small (r : ℝ) : ∀ᶠ w : K in 𝓝[≠] 0, r * ‖w‖ < 1 :=
    (show ∀ᶠ w : K in 𝓝 0, r * ‖w‖ < 1 from
      (continuousAt_const.mul continuousAt_id.norm).eventually
        (gt_mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds
  have curv : sigmaCurv (X*B) * X^2 =
      C (-1) * (D.X₀ + X^2*offset) * (X*B)^2 := by
    have hx : sigmaCurv (X : PowerSeries K) = -1 := by simp [sigmaCurv]
    rw [sigmaCurv_mul,hx,hc,hv,map_neg,map_one]
    ring
  filter_upwards [(d.germPoint_eventually p h₁ h₃).filter_mono nhdsWithin_le_nhds,
    small R,small S,small D.B,show ∀ᶠ w : K in 𝓝[≠] 0, w ≠ 0 from self_mem_nhdsWithin]
    with w hw wr ws wd wn
  obtain ⟨a,b,ha,hb,hb0,hns,he⟩ := hw wn
  have ser {P : PowerSeries K} {u r : ℝ} (bound : ∀ n, ‖coeff n P‖ ≤ u*r^n)
      (pos : 0 ≤ r) (sm : r*‖w‖ < 1) : SeriesValue w P (hValue P w) := by
    have hs := hValue_summable bound pos sm
    exact ⟨hs.of_norm.hasSum,hs⟩
  have hx := ser (P := D.X₀) (u := 1) (fun n => by simpa using D.hX n)
    (zero_le_one.trans D.hB) wd
  have x2 := SeriesValue.X_pow w 2
  have eq := (hx.mul hb).unique_of_eq (x2.mul ha) (by rw [hv,d.coordinate])
  have ex : hValue D.X₀ w = w^2 * affineCoords W.toAffine (d.germPoint w) false := by
    rw [he]
    change hValue D.X₀ w = w^2 * (a/b)
    rw [← mul_div_assoc,eq_div_iff hb0]
    exact eq
  have H := ((SeriesValue.const w (-1)).mul (hx.add (x2.mul (ser ho hS ws)))).mul
    ((ser hσ hR wr).pow 2)
  rw [← curv,ex] at H
  have val : SeriesValue w (sigmaCurv (X*B))
      (-(affineCoords W.toAffine (d.germPoint w) false + hValue offset w)*(hValue (X*B) w)^2) := by
    apply SeriesValue.cancel_X_pow (m := 2) wn
    convert H using 1
    ring
  exact val.1.tsum_eq

include alg ell h₁ h₃ hv in
theorem sigmaTranslateConst (B : PowerSeries K) (a : K)
    (hc : sigmaCurv B = -(v+C a)*B^2)
    {A R : ℝ} (hσ : ∀ n, ‖coeff n (X*B)‖ ≤ A*R^n) (hR : 0 ≤ R) :
    ∀ᶠ w : K in 𝓝[≠] 0, hValue (sigmaCurv (X*B)) w =
      -(affineCoords W.toAffine (d.germPoint w) false + a)*(hValue (X*B) w)^2 := by
  have ho : ∀ n, ‖coeff n (C a)‖ ≤ ‖a‖*(1:ℝ)^n := by
    intro n
    cases n <;> simp [coeff_C]
  filter_upwards [D.sigmaTranslate p d h₁ h₃ hv B (C a) hc hσ hR ho zero_le_one] with w hw
  rwa [show hValue (C a) w = a from (SeriesValue.const w a).1.tsum_eq] at hw

end Q484.JointCrystal.CurveBoxShort
