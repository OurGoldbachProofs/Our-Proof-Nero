import Q484.Signed.SigmaWeierstrass
import Q484.Signed.SigmaChartRegular

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

theorem sigma_ode_equation (E : WeierstrassCurve K) (t w : PowerSeries K)
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0)
    (dt : derivative t = 1 - C E.a₂ * t ^ 2 - 2 * C E.a₄ * t * w - 3 * C E.a₆ * w ^ 2)
    (dw : derivative w = 3 * t ^ 2 + 2 * C E.a₂ * t * w + C E.a₄ * w ^ 2) :
    w = t ^ 3 + C E.a₂ * t ^ 2 * w + C E.a₄ * t * w ^ 2 + C E.a₆ * w ^ 3 := by
  let f := w - (t ^ 3 + C E.a₂ * t ^ 2 * w + C E.a₄ * t * w ^ 2 + C E.a₆ * w ^ 3)
  have h0 : constantCoeff f = 0 := by simp [f,ht,hw]
  have hd : derivative f = 0 := by
    unfold f
    simp only [pow_succ, pow_zero, one_mul, map_sub, map_add, Derivation.leibniz,
      smul_eq_mul, derivative_C, dt, dw]
    ring
  apply sub_eq_zero.mp
  change f = 0
  ext n
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff] using h0
  | succ n =>
    have h := congrArg (coeff n) hd
    rw [coeff_derivative,map_zero] at h
    rw [map_zero]
    exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)

theorem sigma_ode_regular (E : WeierstrassCurve K) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    {t w u : PowerSeries K} (ht : t = X * u) (hu : constantCoeff u = 1)
    (he : sigmaEven u) (hw : constantCoeff w = 0)
    (hwodd : ∀ n : ℕ, Even n → coeff n w = 0)
    (h : w = t ^ 3 + C E.a₂ * t ^ 2 * w + C E.a₄ * t * w ^ 2 + C E.a₆ * w ^ 3) :
    ∃ v : PowerSeries K, sigmaEven v ∧ (1 + X ^ 2 * v) * w = X ^ 2 * t := by
  obtain ⟨v,hv⟩ := sigma_weierstrass_chart E t w u 1 one_ne_zero ht hu he hw
    (by simpa [h1,h3] using h) h1 h3
  simp only [map_one,one_pow,one_mul] at hv
  have hw0 : w ≠ 0 := by
    intro hz
    rw [hz,mul_zero,ht] at hv
    have hn : u ≠ 0 := fun e => one_ne_zero (by rw [← hu,e,map_zero])
    exact (mul_ne_zero (pow_ne_zero 2 PowerSeries.X_ne_zero)
      (mul_ne_zero PowerSeries.X_ne_zero hn)) hv.symm
  have hrw : rescale (-1 : K) w = -w := by
    ext n
    rw [coeff_rescale,map_neg]
    rcases Nat.even_or_odd n with hn | hn
    · rw [hwodd n hn,mul_zero,neg_zero]
    · rw [hn.neg_one_pow,neg_one_mul]
  have hru : rescale (-1 : K) u = u := by
    ext n
    rw [coeff_rescale]
    rcases Nat.even_or_odd n with hn | hn
    · rw [hn.neg_one_pow,one_mul]
    · rw [he n hn,mul_zero]
  have hrt : rescale (-1 : K) t = -t := by rw [ht,map_mul,rescale_X,hru]; simp
  have hrv : rescale (-1 : K) (1 + X ^ 2 * v) = 1 + X ^ 2 * v := by
    apply mul_right_cancel₀ hw0
    have hh := congrArg (rescale (-1 : K)) hv
    rw [map_mul,hrw,map_mul,hrt,map_pow,rescale_X] at hh
    rw [hv]
    simpa using hh
  refine ⟨v,sigma_chart_even_tail ?_,hv⟩
  intro i hi
  have hh := congrArg (coeff i) hrv
  rw [coeff_rescale,hi.neg_one_pow,neg_one_mul] at hh
  exact neg_eq_self.mp hh

end Q484.Signed
