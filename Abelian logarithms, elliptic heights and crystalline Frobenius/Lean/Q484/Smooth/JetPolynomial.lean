import Q484.Smooth.JetPower
import Q484.Smooth.PhaseAction

namespace Q484.Smooth
open Q484.Compression MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (full : Finset σ) (m J : ℕ)

theorem retainedPoly_one :
    retainedMatrix full m J (polyMul (1 : MvPolynomial σ ℂ)) = 1 := by
  ext i j
  let e : RetainedBox full m J → σ →₀ ℕ := fun a => a.val.val
  have he : Function.Injective e := fun _ _ h => Subtype.ext
    ((ExponentBox.inclusion full m (J + full.card * (m-1))).injective h)
  change ((1 : MvPolynomial σ ℂ) * monomial (e j) 1).coeff (e i) = _
  rw [one_mul, coeff_monomial, Matrix.one_apply]
  simp [he.eq_iff, eq_comm]

theorem retainedPoly_pow (P : MvPolynomial σ ℂ) (n : ℕ) :
    retainedMatrix full m J (polyMul (P ^ n)) =
      (retainedMatrix full m J (polyMul P)) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, retainedPoly_one]
  | succ n ih => rw [pow_succ, retained_product, ih, pow_succ]

theorem retainedPoly_series (P : MvPolynomial σ ℂ) (T : ℕ) :
    jetSeries T (retainedMatrix full m J (polyMul P)) =
      retainedMatrix full m J (polyMul (phaseCoupling T expWeight P)) := by
  unfold jetSeries
  simp only [← retainedPoly_pow]
  ext i j : 1
  rw [Matrix.sum_apply]
  let e : RetainedBox full m J → σ →₀ ℕ := fun a => a.val.val
  change _ = (phaseCoupling T expWeight P * monomial (e j) 1).coeff (e i)
  rw [phaseCoupling, Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc, coeff_C_mul]
  rfl

theorem jetPolynomial (z : σ → ℂ) :
    jetSeries (J + full.card * (m-1)) (retainedMatrix full m J (polyMul (phaseLinear z))) =
      phaseAction full m J (0,z) := by
  simp only [retainedPoly_series, phaseAction, Complex.exp_zero, one_smul]

theorem jetPolynomial_succ (z : σ → ℂ) :
    jetSeries (J + full.card * (m-1) + 1) (retainedMatrix full m J (polyMul (phaseLinear z))) =
      phaseAction full m J (0,z) := by
  rw [← jetPolynomial, retainedPoly_series, retainedPoly_series]
  apply retained_coeff_eq
  intro d hd
  unfold phaseCoupling
  rw [coeff_sum, coeff_sum, Finset.sum_range_succ, coeff_C_mul,
    pow_coeff_zero_below _ (phaseLinear_coeff z) _ d hd, mul_zero, add_zero]

end Q484.Smooth
