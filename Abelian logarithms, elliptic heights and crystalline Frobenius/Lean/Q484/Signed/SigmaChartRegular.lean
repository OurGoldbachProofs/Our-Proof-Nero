import Q484.Signed.SigmaWeierstrass
import Q484.Signed.SigmaParameter

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [Field K]

private theorem sigma_rescale_C (a : K) :
    rescale (-1 : K) (C a) = C a := by
  ext i
  rw [coeff_rescale, coeff_C]
  split <;> simp_all

private theorem sigma_reflect_even {u : PowerSeries K} (he : sigmaEven u) :
    rescale (-1 : K) u = u := by
  ext i
  rw [coeff_rescale]
  rcases Nat.even_or_odd i with hi | hi
  · rw [hi.neg_one_pow, one_mul]
  · rw [he i hi, mul_zero]

private theorem sigma_chart_reflect (t w : PowerSeries K) (a b c : K)
    (ht : rescale (-1 : K) t = -t) (ht0 : constantCoeff t = 0)
    (hw : constantCoeff w = 0)
    (h : w = t ^ 3 + C a * t ^ 2 * w + C b * t * w ^ 2 + C c * w ^ 3) :
    rescale (-1 : K) w = -w := by
  let z := rescale (-1 : K) w
  have hz : constantCoeff z = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    simp [z, coeff_rescale, coeff_zero_eq_constantCoeff, hw]
  have hr := congrArg (rescale (-1 : K)) h
  simp only [map_add, map_mul, map_pow, sigma_rescale_C, ht] at hr
  let d := 1 - C a * t ^ 2 - C b * t * (w - z) - C c * (w ^ 2 - w * z + z ^ 2)
  have hd : d ≠ 0 := by
    intro he
    have hc := congrArg constantCoeff he
    simp [d, ht0, hw, hz] at hc
  apply eq_neg_of_add_eq_zero_left
  apply (mul_eq_zero.mp (show (z + w) * d = 0 from ?_)).resolve_right hd
  unfold d z
  linear_combination hr + h

/-- In the chart [t:-1:w] the third coordinate is odd, and the
regularized horizontal coordinate is an even unit with value one. -/
theorem sigma_chart_regular [CharZero K] (E : WeierstrassCurve K)
    (L t w : PowerSeries K) (l : K) (hl : l ≠ 0)
    (h0 : constantCoeff L = 0) (hd : sigmaEven (derivative L))
    (hL : coeff 1 L = 1) (hc : PowerSeries.subst t L = C l * X)
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0)
    (h : w + (-C E.a₁) * t * w - C E.a₃ * w ^ 2 =
      t ^ 3 + C E.a₂ * t ^ 2 * w + C E.a₄ * t * w ^ 2 + C E.a₆ * w ^ 3)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) :
    rescale (-1 : K) w = -w ∧ w ≠ 0 ∧
      ∃ v : PowerSeries K, sigmaEven (1 + X ^ 2 * v) ∧
        (1 + X ^ 2 * v) * w = C l ^ 2 * X ^ 2 * t := by
  obtain ⟨u,htu,he,hu⟩ := sigma_parameter L t l ht (by simp [hL]) (sigma_log_odd h0 hd) hc
  rw [hL, div_one] at hu
  obtain ⟨v,hv⟩ := sigma_weierstrass_chart E t w u l hl htu hu he hw h h1 h3
  have hrt : rescale (-1 : K) t = -t := by
    rw [htu, map_mul, rescale_X, sigma_reflect_even he]
    simp
  simp only [h1, h3, map_zero, neg_zero, zero_mul, add_zero, sub_zero] at h
  have hr := sigma_chart_reflect t w _ _ _ hrt ht hw h
  have hw0 : w ≠ 0 := by
    intro hz
    have hu0 : u ≠ 0 := fun e => hl (by rw [← hu, e, map_zero])
    have hcl : C l ≠ (0 : PowerSeries K) := by simpa using hl
    rw [hz, mul_zero, htu] at hv
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hcl) (pow_ne_zero 2 PowerSeries.X_ne_zero))
      (mul_ne_zero PowerSeries.X_ne_zero hu0)) hv.symm
  refine ⟨hr, hw0, v, ?_, hv⟩
  have hrv : rescale (-1 : K) (1 + X ^ 2 * v) = 1 + X ^ 2 * v := by
    apply mul_right_cancel₀ hw0
    have hh := congrArg (rescale (-1 : K)) hv
    rw [map_mul, hr, map_mul, hrt, map_mul, map_pow, sigma_rescale_C, map_pow, rescale_X] at hh
    rw [hv]
    simpa using hh
  intro i hi
  have hh := congrArg (coeff i) hrv
  rw [coeff_rescale, hi.neg_one_pow, neg_one_mul] at hh
  exact neg_eq_self.mp hh

theorem sigma_chart_even_tail {v : PowerSeries K}
    (h : sigmaEven (1 + X ^ 2 * v)) : sigmaEven v := by
  intro i hi
  have he := h (2 + i) (by rw [Nat.odd_iff] at hi ⊢; omega)
  rw [map_add, coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel_left] at he
  simpa [coeff_one, show 2 + i ≠ 0 by omega] using he

end Q484.Signed
