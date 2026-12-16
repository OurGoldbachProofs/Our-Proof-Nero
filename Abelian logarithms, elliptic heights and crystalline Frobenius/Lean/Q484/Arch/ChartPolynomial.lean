import Q484.Arch.SectionPolynomial
import Q484.Arch.PolyRound
import Q484.Arch.Support
import Q484.Arch.Approximation

namespace Q484.Arch

open MvPolynomial

/-- One polynomial over the given number field for all evaluation points,
with a degree budget fixed before the dyadic approximation. -/
theorem chart_polynomial {σ F : Type*} [Fintype σ] [Field F]
    (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I)
    (P Z : MvPolynomial σ ℂ) (M bits D : ℕ)
    (hd : P.totalDegree + M * Z.totalDegree ≤ D)
    {B R W : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hP : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z P‖ ≤ B)
    (hZ : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z Z‖ ≤ R) :
    ∃ q : MvPolynomial σ F, q.totalDegree ≤ D ∧
      (∀ e, ∃ a b : ℤ, (2 : F) ^ bits * q.coeff e = (a : F) + (b : F) * i) ∧
      (∀ τ : F →+* ℂ, (∑ e ∈ q.support, ‖τ (q.coeff e)‖) ≤
        ((D : ℝ) + 1) ^ Fintype.card σ * (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) ∧
      ∀ (z : σ → ℂ) (f h u : ℂ) (η K : ℝ), (∀ j, ‖z j‖ ≤ W) →
        0 < η → 4 * η ≤ ‖h‖ → ‖u‖ ≤ K * (2 * η) ^ M →
        8 * ‖eval z Z‖ ≤ (M : ℝ) → eval z P = (f * h ^ M - u) / h ^ M →
        ‖eval z (MvPolynomial.map ρ q) - f * Complex.exp (eval z Z)‖ ≤
          2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card σ * W ^ D) +
          (K * Real.exp ‖eval z Z‖ + 2 * ‖f‖) * (1 / 2 : ℝ) ^ M := by
  let p := P * expPolynomial Z M
  have hp : p.totalDegree ≤ D := (sectionPolynomial_totalDegree P Z M).trans hd
  obtain ⟨q, _, hq, hden, hmass, herr⟩ := gaussianDyadic_polynomial ρ i hi bits p
  refine ⟨q, hq.trans hp, hden, ?_, ?_⟩
  · intro τ
    have hcard : (p.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ Fintype.card σ := by
      exact_mod_cast Q484.Quant.supportCardBound p hp
    have hs : (∑ e ∈ p.support, ‖p.coeff e‖) ≤ p.support.card * (B * Real.exp R) := by
      refine (Finset.sum_le_sum (s := p.support) fun e _ =>
        sectionPolynomial_coeff_le P Z M e hP hZ).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    refine (hmass τ).trans ((add_le_add hs le_rfl).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  intro z f h u η K hw hη hh hu hz he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (eval z p) _).trans (add_le_add ?_ ?_)
  · refine (herr z).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (support_monomial_mass p z hW hw).trans ?_
    exact mul_le_mul
      (pow_le_pow_left₀ (by positivity) (add_le_add (Nat.cast_le.mpr hp) le_rfl) _)
      (pow_le_pow_right₀ hW hp) (pow_nonneg (zero_le_one.trans hW) _) (by positivity)
  · unfold p
    rw [map_mul, eval_expPolynomial, he]
    exact character_error _ _ _ _ M hη hh hu hz

end Q484.Arch
