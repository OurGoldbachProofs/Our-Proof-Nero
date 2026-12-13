import LebBase
import LebNearMomPoly

open Polynomial Complex
namespace Leb
variable {n : ℕ} {x : Fin n → ℝ}

lemma frac_unit (t : ℝ) : ‖1 - cis t ^ 2‖ = 2 * |Real.sin t| := by
  have h : 1 - cis t ^ 2 = -2 * I * cis t * ↑(Real.sin t) := by
    simp only [cis,ofReal_sin,Complex.sin]
    have hz := Complex.exp_ne_zero ((t : ℂ) * I)
    field_simp
    <;> ring_nf
    <;> simp [Complex.I_sq,Complex.exp_neg,hz,sub_eq_add_neg]
  rw [h]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  simp [cis]

lemma frac_algebra (t : ℝ) (z d : ℂ) :
    (1 - cis t ^ 2) / ((z - cis t) * d) =
    (1 - cis t ^ 2) / (-cis t * d) * (1 / (1 - z * cis (-t))) := by
  have eq : cis (-t) = (cis t)⁻¹ := by simp [cis, exp_neg]
  have nz : cis t ≠ 0 := exp_ne_zero _
  rw [eq, div_mul_div_comm, mul_one]
  congr 1
  field_simp
  ring

lemma frac_sum (hn : 2 ≤ n) (inj : Function.Injective fun j => cis (phi x j))
    (z : ℂ) (hz : F x z ≠ 0) :
    (1 - z^2) / F x z =
      ∑ j, ((1 - cis (phi x j)^2) / (-cis (phi x j) * ∏ k ∈ Finset.univ.erase j,
        (cis (phi x j) - cis (phi x k)))) * (1 / (1 - z * cis (-phi x j))) := by
  have hd : (1 - X^2 : ℂ[X]).degree < (Fintype.card (Fin n × Bool) : WithBot ℕ) := by
    apply lt_of_le_of_lt (degree_sub_le _ _)
    simp only [degree_one, degree_X_pow, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact max_lt (by norm_cast; omega) (by norm_cast; omega)
  have eq := simpleFraction inj _ hd z (fun j =>
    sub_ne_zero.mp ((Finset.prod_ne_zero_iff.mp hz) j (Finset.mem_univ _)))
  simp only [eval_sub,eval_pow,eval_X,eval_one] at eq
  rw [show F x z = ∏ j, (z - cis (phi x j)) from rfl,eq]
  exact Finset.sum_congr rfl fun j _ => frac_algebra _ _ _
end Leb
