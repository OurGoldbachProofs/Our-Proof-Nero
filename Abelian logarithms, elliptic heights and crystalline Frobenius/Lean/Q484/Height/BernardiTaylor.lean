import Q484.Height.BernardiFW
import Q484.Height.BernardiParity
import Q484.Signed.SigmaRatio

namespace Q484.Height
open PowerSeries

variable {K : Type*} [CommRing K]

/-- Taylor expansion of σ(t+uX), with t as outer variable. -/
noncomputable def bernardiTaylor (σ : PowerSeries K) (u : K) :
    PowerSeries (PowerSeries K) :=
  PowerSeries.mk fun i => PowerSeries.mk fun n =>
    ((n+i).choose i : K) * coeff (n+i) σ * u^n

theorem bernardiTaylor_coeff (σ : PowerSeries K) (u : K) (i n : ℕ) :
    coeff n (coeff i (bernardiTaylor σ u)) =
      ((n+i).choose i : K) * coeff (n+i) σ * u^n := by
  rw [bernardiTaylor, coeff_mk, coeff_mk]

@[simp] theorem bernardiTaylor_zero (σ : PowerSeries K) (u : K) :
    constantCoeff (bernardiTaylor σ u) = rescale u σ := by
  rw [← coeff_zero_eq_constantCoeff]
  ext n
  rw [bernardiTaylor_coeff, coeff_rescale]
  simp [mul_comm]

@[simp] theorem bernardiTaylor_first (σ : PowerSeries K) (u : K) :
    constantCoeff (derivative (bernardiTaylor σ u)) = rescale u (derivative σ) := by
  rw [← coeff_zero_eq_constantCoeff, coeff_derivative]
  simp only [Nat.cast_zero, zero_add, mul_one]
  ext n
  rw [bernardiTaylor_coeff, coeff_rescale, coeff_derivative, Nat.choose_one_right]
  push_cast
  ring

private theorem bernardi_choose_two (n : ℕ) :
    ((n+2).choose 2 : K) * 2 = ((n : K)+1)*((n : K)+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n.succ + 2 = (n+2).succ by omega, Nat.choose_succ_succ,
      Nat.choose_one_right]
    push_cast
    linear_combination ih

@[simp] theorem bernardiTaylor_second (σ : PowerSeries K) (u : K) :
    constantCoeff (derivative (derivative (bernardiTaylor σ u))) =
      rescale u (derivative (derivative σ)) := by
  rw [← coeff_zero_eq_constantCoeff, coeff_derivative, coeff_derivative]
  simp only [Nat.cast_zero, zero_add, mul_one, Nat.cast_one, one_add_one_eq_two]
  ext n
  rw [mul_two, map_add, bernardiTaylor_coeff, coeff_rescale, coeff_derivative,
    coeff_derivative]
  push_cast
  linear_combination coeff (n+2) σ * u^n * bernardi_choose_two (K := K) n

open Q484.Signed

theorem bernardiTaylor_fw {F : Type*} [Field F] (σ : PowerSeries F) (u v : F)
    (odd : ∀ n : ℕ, Even n → coeff n σ = 0) (norm : coeff 1 σ = 1)
    (fw : bernardiTaylor σ 0 * C (rescale (u+v) σ) * bernardiTaylor σ (v-u) =
      bernardiTaylor σ v * C (rescale u (derivative σ)) * bernardiTaylor σ (-u) * C (rescale v σ) +
      bernardiTaylor σ v * C (rescale u σ) * derivative (bernardiTaylor σ (-u)) * C (rescale v σ) +
      bernardiTaylor σ v * C (rescale u σ) * bernardiTaylor σ (-u) * C (rescale v (derivative σ)) -
      derivative (bernardiTaylor σ v) * C (rescale u σ) * bernardiTaylor σ (-u) * C (rescale v σ)) :
    rescale (u+v) σ * rescale (u-v) σ =
      (rescale v σ)^2 * rescale u (sigmaCurv σ) - (rescale u σ)^2 * rescale v (sigmaCurv σ) := by
  simp only [sigmaCurv, map_sub, map_mul, map_pow]
  refine bernardi_fw_addition (bernardiTaylor σ 0) (bernardiTaylor σ (-u))
    (bernardiTaylor σ v) (bernardiTaylor σ (v-u)) _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
    (bernardiTaylor_zero σ v) (bernardiTaylor_first σ v) (bernardiTaylor_second σ v) ?_ fw
  · rw [bernardiTaylor_zero]
    ext n
    cases n with
    | zero => rw [coeff_rescale, odd 0 (by simp), mul_zero, map_zero]
    | succ n => simp [coeff_rescale]
  · rw [bernardiTaylor_first]
    ext n
    cases n with
    | zero => rw [coeff_rescale, coeff_derivative, coeff_zero_eq_constantCoeff]; simp [norm]
    | succ n => simp [coeff_rescale]
  · rw [bernardiTaylor_zero, bernardi_rescale_neg σ odd]
  · rw [bernardiTaylor_first, bernardi_derivative_rescale_neg σ odd]
  · rw [bernardiTaylor_second, bernardi_second_rescale_neg σ odd]
  · rw [bernardiTaylor_zero, ← neg_sub u v, bernardi_rescale_neg σ odd]

end Q484.Height

