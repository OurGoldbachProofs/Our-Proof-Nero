import Q484.Quant.Support
import Q484.Readout.NodeTranslate

namespace Q484.Quant
open Filter MvPolynomial Q484.Main Q484.Readout

variable {ι : Type}

theorem rationalEvalComplex (f : MvPolynomial ι ℤ) (z : ι → ℂ) :
    aeval z (MvPolynomial.map (algebraMap ℤ ℚ) f) =
      eval z (MvPolynomial.map (algebraMap ℤ ℂ) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, map_X, aeval_X, eval_X, hf]

theorem rationalEvalAnchor (f : MvPolynomial ι ℤ) (a : ι → ℤ) :
    aeval (fun i => (a i : ℂ)) (MvPolynomial.map (algebraMap ℤ ℚ) f) =
      (eval a f : ℂ) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg, Int.cast_add]
  | mul_X f i hf => simp only [map_mul, map_X, aeval_X, eval_X, hf, Int.cast_mul]

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem integerNodeBound (f : MvPolynomial ι ℤ) (z : ι → ℂ)
    {B : ℝ} (hb : 1 ≤ B) (hz : ‖z‖ ≤ B) (hc : ∀ t, |(f.coeff t : ℝ)| ≤ B)
    {r : ℕ} (hd : f.totalDegree ≤ r) :
    ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) f)‖ ≤
      (f.support.card : ℝ) * (B * (B ^ r) ^ Fintype.card ι) := by
  have hb0 : 0 ≤ B := zero_le_one.trans hb
  have hinj : Function.Injective (algebraMap ℤ ℂ) := by
    intro x y h
    change (x : ℂ) = (y : ℂ) at h
    exact_mod_cast h
  rw [rationalEvalComplex, MvPolynomial.eval_eq', support_map_of_injective f hinj]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro m hm
  rw [norm_mul, norm_prod, coeff_map]
  refine mul_le_mul ?_ ?_ (by positivity) hb0
  · simpa using hc m
  · rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
    intro i _
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans hz) _).trans
      (pow_le_pow_right₀ hb ((monomial_le_degreeOf i hm).trans
        ((degreeOf_le_totalDegree f i).trans hd)))

theorem node_growth_uniform (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (b : ι → ℂ)
    (r D : ℕ) :
    ∃ d : ℕ, ∀ᶠ m : ℕ in atTop, ∀ f : MvPolynomial ι ℤ, f.totalDegree ≤ r →
      (∀ t, |(f.coeff t : ℝ)| ≤ (m : ℝ)^D) → ∀ a : ι → ℤ, eval a f ≠ 0 →
      ∀ z : ι → ℂ, ‖z‖ ≤ (m : ℝ)^D →
      ‖translate k τ U b z‖ ≤ (m : ℝ)^d ∧
      ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) f) /
        aeval (fun i => (a i : ℂ)) (MvPolynomial.map (algebraMap ℤ ℚ) f)‖ ≤
        (m : ℝ)^d := by
  obtain ⟨s, hs⟩ := eventually_norm_translate_le k τ U b D
  refine ⟨max s (1 + (D + D * r * Fintype.card ι)), ?_⟩
  filter_upwards [hs, eventually_ge_atTop 1,
    eventually_ge_atTop ((r + 1) ^ Fintype.card ι)] with m hm hm1 hcard
  intro f hd hc a ha z hz
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  refine ⟨(hm z hz).trans (pow_le_pow_right₀ h1 (le_max_left ..)), ?_⟩
  rw [rationalEvalAnchor, norm_div]
  have ha1 : (1 : ℝ) ≤ ‖(eval a f : ℂ)‖ := by
    have h : (1 : ℤ) ≤ |eval a f| := by
      have hp := abs_pos.mpr ha
      omega
    rw [Complex.norm_intCast]
    exact_mod_cast h
  refine (div_le_self (norm_nonneg _) ha1).trans ?_
  refine (integerNodeBound f z (one_le_pow₀ h1) hz hc hd).trans ?_
  refine le_trans ?_ (pow_le_pow_right₀ h1 (le_max_right ..))
  rw [pow_add, pow_one, pow_add, pow_mul, pow_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (supportCardBound f hd).trans hcard

end Q484.Quant
