import Q484.JointCrystal.CurveBoxShortEvaluate
import Q484.JointCrystal.CurveBoxShortPoint
import Q484.Signed.SigmaGermPoint

namespace Q484.JointCrystal.CurveBoxShort
open Q484.HeightGrid Q484.Signed Q484.Crystal PowerSeries Filter Topology
set_option maxHeartbeats 2400000

variable {K V : Type} [NontriviallyNormedField K] [CompleteSpace K]

theorem shortValue_zero {P : PowerSeries K} {B : ℝ} (hb : 0 ≤ B)
    (hP : ∀ n, ‖P.coeff n‖ ≤ B^n) (hz : constantCoeff P = 0) :
    Tendsto (hValue P) (𝓝[≠] (0 : K)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall : ∀ᶠ u : K in 𝓝 0, B * ‖u‖ < min (1/2) (ε/2) :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp; positivity))
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds] with u hu
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hu
  have hs := hValue_summable (P := P) (A := 1) (fun n => by simpa using hP n)
    hb (show B * ‖u‖ < 1 by linarith)
  have ht : Summable (fun n : ℕ => ‖P.coeff (n+1) * u^(n+1)‖) :=
    (summable_nat_add_iff 1).mpr hs
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (B * ‖u‖)
  rw [dist_zero_right,hValue,hs.of_norm.tsum_eq_zero_add,coeff_zero_eq_constantCoeff,
    hz,zero_mul,zero_add]
  refine (norm_tsum_le_tsum_norm ht).trans_lt ((ht.tsum_le_tsum ?_ hg).trans_lt ?_)
  · intro n
    rw [norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_right (hP _) (by positivity : 0 ≤ ‖u‖^(n+1))).trans ?_
    rw [← mul_pow,pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1.le _) (by positivity)
  · rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)]
    norm_num
    linarith

variable [CharZero K] [IsUltrametricDist K] [DecidableEq K] [AddCommGroup V]
    (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime] [alg : NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve K} [ell : W.IsElliptic] {v : PowerSeries K}
    (d : SigmaFormalChart W v) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)

include alg ell h₁ h₃ ht hX hY

theorem shortGermCoords :
    ∀ᶠ u : K in 𝓝[≠] 0, d.germPoint u ≠ 0 ∧
      affineCoords W.toAffine (d.germPoint u) false ≠ 0 ∧
      2 * affineCoords W.toAffine (d.germPoint u) true ≠ 0 ∧
      (affineCoords W.toAffine (d.germPoint u) false)⁻¹ = hValue (hQInv D.X₀) u ∧
      (2 * affineCoords W.toAffine (d.germPoint u) true)⁻¹ = hValue (hRInv D.Y₀) u ∧
      -2 * affineCoords W.toAffine (d.germPoint u) false /
        (2 * affineCoords W.toAffine (d.germPoint u) true) = hValue d.t u := by
  have hsmall : ∀ᶠ u : K in 𝓝 0, D.B * ‖u‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  filter_upwards [(d.germPoint_eventually p h₁ h₃).filter_mono nhdsWithin_le_nhds,
    hsmall.filter_mono nhdsWithin_le_nhds,
    show ∀ᶠ u : K in 𝓝[≠] 0, u ≠ 0 from self_mem_nhdsWithin] with u hp hu hn
  obtain ⟨a,b,ha,hb,hb0,hns,he⟩ := hp hn
  obtain ⟨eq,er,nt⟩ := D.shortEvaluate d ht hX hY hu
  have ea : hValue d.t u = a := ha.1.tsum_eq
  have eb : hValue d.w u = b := hb.1.tsum_eq
  have na := ea.symm.trans_ne (nt hn)
  rw [he,eq,er,ea,eb]
  simp only [affineCoords, Bool.false_eq_true, ite_false, ite_true]
  refine ⟨(by intro h; cases h), div_ne_zero na hb0,
    mul_ne_zero (by norm_num) (div_ne_zero (by norm_num) hb0), ?_, ?_, ?_⟩
  · rw [inv_div]
  · field_simp
  · field_simp

theorem shortGerm :
    (∀ᶠ u : K in 𝓝[≠] 0, d.germPoint u ≠ 0) ∧
    (∀ᶠ u : K in 𝓝[≠] 0, affineCoords W.toAffine (d.germPoint u) false ≠ 0) ∧
    (∀ᶠ u : K in 𝓝[≠] 0, 2 * affineCoords W.toAffine (d.germPoint u) true ≠ 0) ∧
    Tendsto (fun u => (affineCoords W.toAffine (d.germPoint u) false)⁻¹) (𝓝[≠] (0 : K)) (𝓝 0) ∧
    Tendsto (fun u => (2 * affineCoords W.toAffine (d.germPoint u) true)⁻¹) (𝓝[≠] (0 : K)) (𝓝 0) := by
  have h := D.shortGermCoords p d h₁ h₃ ht hX hY
  obtain ⟨_,hq,hr⟩ := hParameter_bound D.hx D.hy D.hB D.h₂ D.hX D.hY
  have hb := zero_le_one.trans D.hB
  exact ⟨h.mono (fun _ a => a.1), h.mono (fun _ a => a.2.1), h.mono (fun _ a => a.2.2.1),
    (shortValue_zero hb hq hQInv_zero).congr' (h.mono (fun _ a => a.2.2.2.1.symm)),
    (shortValue_zero hb hr hRInv_zero).congr' (h.mono (fun _ a => a.2.2.2.2.1.symm))⟩

end Q484.JointCrystal.CurveBoxShort

