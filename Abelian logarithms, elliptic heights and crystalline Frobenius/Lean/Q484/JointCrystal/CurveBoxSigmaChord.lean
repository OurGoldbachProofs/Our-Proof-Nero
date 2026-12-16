import Q484.Height.BernardiSeriesUnique
import Q484.Signed.SigmaPointValue
import Q484.Signed.SigmaRatio

namespace Q484.JointCrystal
open PowerSeries Q484.Signed Q484.Height Topology Filter
set_option maxHeartbeats 3200000
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]

theorem curveBoxSeriesAtZero (F : PowerSeries K) : SeriesValue 0 F (constantCoeff F) := by
  have h : ∀ n : ℕ, n ≠ 0 → coeff n F * (0 : K)^n = 0 := by
    intro n hn
    rw [zero_pow hn,mul_zero]
  constructor
  · simpa [coeff_zero_eq_constantCoeff] using hasSum_single 0 h
  · exact (hasSum_single 0 (f := fun n : ℕ => ‖coeff n F * (0 : K)^n‖)
      (fun n hn => by rw [h n hn,norm_zero])).summable

theorem curveBoxSigmaChord (s A X₀ Z offset : PowerSeries K) (x : K)
    (hs : constantCoeff s = 0) (hz : constantCoeff Z ≠ 0)
    (data : ∀ᶠ q in 𝓝[≠] (0 : K), ∃ a m u w b : K,
      SeriesValue q s a ∧ SeriesValue q A (a*m) ∧
      SeriesValue q X₀ (q^2*u) ∧ SeriesValue q Z w ∧ SeriesValue q offset b ∧
      SeriesValue q (sigmaCurv Z) (-(m^2-x-u+b)*w^2)) :
    ∃ r : PowerSeries K, sigmaCurv Z = -(r+offset)*Z^2 ∧
      s^2*r*X^2 = A^2*X^2 - s^2*(C x*X^2+X₀) := by
  have eq : s^2*(C x*X^2+X₀)*Z^2 =
      A^2*X^2*Z^2+s^2*X^2*(sigmaCurv Z+offset*Z^2) := by
    apply bernardi_series_unique_of_exists
    filter_upwards [eventually_nhdsWithin_iff.mp data] with q h
    by_cases hq : q = 0
    · subst q
      refine ⟨_,curveBoxSeriesAtZero _,?_⟩
      convert curveBoxSeriesAtZero
        (A^2*X^2*Z^2+s^2*X^2*(sigmaCurv Z+offset*Z^2)) using 1
      simp [hs]
    obtain ⟨a,m,u,w,b,ha,hm,hu,hw,hb,hc⟩ := h hq
    have h2 := SeriesValue.X_pow q 2
    refine ⟨_,((ha.pow 2).mul (((SeriesValue.const q x).mul h2).add hu)).mul (hw.pow 2),?_⟩
    have e := (((hm.pow 2).mul h2).mul (hw.pow 2)).add
      (((ha.pow 2).mul h2).mul (hc.add (hb.mul (hw.pow 2))))
    convert e using 1
    ring
  let r := -sigmaCurv Z*(Z⁻¹)^2-offset
  have hd : sigmaCurv Z = -(r+offset)*Z^2 := by
    dsimp only [r]
    rw [sub_add_cancel,neg_mul (sigmaCurv Z),neg_neg,mul_assoc,← mul_pow,
      PowerSeries.inv_mul_cancel _ hz,one_pow,mul_one]
  refine ⟨r,hd,?_⟩
  have nz : Z ≠ 0 := fun e => hz (by rw [e,map_zero])
  apply mul_right_cancel₀ (pow_ne_zero 2 nz)
  rw [hd] at eq
  linear_combination eq

end Q484.JointCrystal


