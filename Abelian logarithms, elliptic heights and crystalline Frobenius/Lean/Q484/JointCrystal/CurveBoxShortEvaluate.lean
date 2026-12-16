import Q484.JointCrystal.CurveBoxShort
import Q484.Signed.SigmaAnalyticChart
import Q484.HeightGrid.HValueUnit

namespace Q484.JointCrystal.CurveBoxShort
open PowerSeries Q484.HeightGrid Q484.Signed
set_option maxHeartbeats 2400000

variable {K V : Type} [NormedField K] [CharZero K] [AddCommGroup V]
    (D : CurveBoxShort K V) {E : WeierstrassCurve K} {v : PowerSeries K}
    (d : SigmaFormalChart E v)

theorem shortFormal (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3) :
    hQInv D.X₀ * d.t = d.w ∧ 2*hRInv D.Y₀ = -d.w := by
  obtain ⟨_,hq,hr⟩ := hParameter_identities D.hx D.hy
  have nx : D.X₀ ≠ 0 := fun h => one_ne_zero (D.hx.symm.trans (by rw [h,map_zero]))
  have ny : D.Y₀ ≠ 0 := fun h => one_ne_zero (D.hy.symm.trans (by rw [h,map_zero]))
  constructor
  · apply mul_left_cancel₀ nx
    rw [← mul_assoc, mul_comm D.X₀, hq, hX]
  · have h2 : (2 : PowerSeries K) * C (-(2 : K)⁻¹) = -1 := by
      have hc : C (2 : K) = (2 : PowerSeries K) := by
        rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
      rw [← hc, ← map_mul, mul_neg, mul_inv_cancel₀ (by norm_num), map_neg, map_one]
    apply mul_right_cancel₀ ny
    rw [mul_assoc, hr, ← mul_assoc, h2, neg_one_mul, neg_mul, mul_comm d.w, hY]

variable [IsUltrametricDist K] [CompleteSpace K]

theorem shortEvaluate (ht : hParameter D.X₀ D.Y₀ = d.t)
    (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)
    {u : K} (hu : D.B*‖u‖ < 1) :
    hValue (hQInv D.X₀) u = hValue d.w u / hValue d.t u ∧
    hValue (hRInv D.Y₀) u = -hValue d.w u / 2 ∧
    (u ≠ 0 → hValue d.t u ≠ 0) := by
  have hB := zero_le_one.trans D.hB
  have sum (P : PowerSeries K) (hp : ∀ n, ‖P.coeff n‖ ≤ D.B^n) :
      Summable (fun n : ℕ => ‖P.coeff n * u^n‖) :=
    hValue_summable (A := 1) (fun n => by simpa using hp n) hB hu
  obtain ⟨hs,hq,hr⟩ := hParameter_bound D.hx D.hy D.hB D.h₂ D.hX D.hY
  rw [ht] at hs
  obtain ⟨eq,er⟩ := D.shortFormal d hX hY
  have ev := hValue_mul (sum _ hq) (sum _ hs)
  rw [eq] at ev
  have en (hn : u ≠ 0) : hValue d.t u ≠ 0 := by
    have nx := (hValue_unit D.hx (fun n =>
      ⟨D.hX n,hSeries_inv_bound D.hx D.hX hB n⟩) hB hu).1
    have sx : ∀ n, ‖(X : PowerSeries K).coeff n‖ ≤ D.B^n := by
      intro n
      by_cases e : n = 1
      · subst n
        simpa using D.hB
      · simpa [coeff_X,e,Ne.symm e] using pow_nonneg hB n
    have ex : hValue (X : PowerSeries K) u = u := by
      unfold hValue
      rw [tsum_eq_single 1]
      · simp
      · intro n e
        simp [coeff_X,e,Ne.symm e]
    have he := (hParameter_identities D.hx D.hy).1
    rw [ht] at he
    have h := hValue_mul (sum _ hs) (sum _ D.hY)
    rw [he,hValue_mul (sum _ sx) (sum _ D.hX),ex] at h
    exact left_ne_zero_of_mul (h.symm.trans_ne (mul_ne_zero hn nx))
  refine ⟨?_,?_,en⟩
  · by_cases hn : u = 0
    · subst u
      have ez (P : PowerSeries K) : hValue P 0 = constantCoeff P := by
        unfold hValue
        rw [tsum_eq_single 0]
        · simp [coeff_zero_eq_constantCoeff]
        · intro n e
          simp [zero_pow e]
      rw [ez,ez,ez,hQInv_zero,d.zero_w,zero_div]
    · exact (eq_div_iff (en hn)).mpr ev.symm
  · rw [eq_div_iff (by norm_num : (2 : K) ≠ 0),mul_comm]
    have h2 : (2 : PowerSeries K) = 1+1 := one_add_one_eq_two.symm
    rw [h2,add_mul,one_mul] at er
    have hv := congrArg (fun P => hValue P u) er
    have sr := (sum _ hr).of_norm
    simp only [hValue, map_add, add_mul, sr.tsum_add sr, map_neg, neg_mul, tsum_neg] at hv
    rw [two_mul]
    exact hv

end Q484.JointCrystal.CurveBoxShort

