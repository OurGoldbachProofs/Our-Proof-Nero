import Q484.Arch.Dyadic

namespace Q484.Arch
open MvPolynomial

/- Line 868. Use the original support throughout, even if some coefficients
   vanish after rounding. The same polynomial works at all evaluation points. -/
theorem gaussianDyadic_polynomial {σ F : Type*} [Field F] (ρ : F →+* ℂ) (i : F)
    (hi : ρ i = Complex.I) (bits : ℕ) (p : MvPolynomial σ ℂ) :
    ∃ q : MvPolynomial σ F, q.support ⊆ p.support ∧ q.totalDegree ≤ p.totalDegree ∧
      (∀ e, ∃ a b : ℤ, (2 : F) ^ bits * q.coeff e = (a : F) + (b : F) * i) ∧
      (∀ τ : F →+* ℂ, (∑ e ∈ q.support, ‖τ (q.coeff e)‖) ≤
        (∑ e ∈ p.support, ‖p.coeff e‖) + p.support.card * (2 / (2 : ℝ) ^ bits)) ∧
      ∀ z : σ → ℂ, ‖eval z (MvPolynomial.map ρ q) - eval z p‖ ≤
        2 / (2 : ℝ) ^ bits * ∑ e ∈ p.support, ‖e.prod (fun j n => z j ^ n)‖ := by
  classical
  obtain ⟨d, a, b, hd, hnorm, herr⟩ :=
    gaussianDyadic_family ρ i hi bits (fun e => p.coeff e)
  let q : MvPolynomial σ F := ∑ e ∈ p.support, monomial e (d e)
  have hcoeff (e : σ →₀ ℕ) : q.coeff e = if e ∈ p.support then d e else 0 := by
    simp [q, MvPolynomial.coeff_monomial]
  have hs : q.support ⊆ p.support := by
    intro e he
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp he) ((hcoeff e).trans (ite_eq_right h))
  refine ⟨q, hs, ?_, ?_, ?_, ?_⟩
  · unfold MvPolynomial.totalDegree
    exact Finset.sup_le fun e he =>
      Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum (fun _ n => n)) (hs he)
  · intro e
    rw [hcoeff]
    by_cases h : e ∈ p.support
    · rw [ite_eq_left h]
      exact ⟨a e, b e, (hd e).1⟩
    · exact ⟨0, 0, by simp [h]⟩
  · intro τ
    calc
      _ ≤ ∑ e ∈ p.support, ‖τ (q.coeff e)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)
      _ ≤ ∑ e ∈ p.support, (‖p.coeff e‖ + 2 / (2 : ℝ) ^ bits) := by
        refine Finset.sum_le_sum fun e he => ?_
        rw [hcoeff, ite_eq_left he]
        exact hnorm τ e
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  · intro z
    have hp : eval z p = ∑ e ∈ p.support, p.coeff e * e.prod (fun j n => z j ^ n) := by
      conv_lhs => rw [MvPolynomial.as_sum p]
      simp only [map_sum, MvPolynomial.eval_monomial]
    rw [hp]
    simp only [q, map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
    exact herr p.support (fun e => e.prod (fun j n => z j ^ n))

end Q484.Arch
