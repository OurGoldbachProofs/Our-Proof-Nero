import Q484.Quant.Integral
import Q484.Quant.Accuracy
import Q484.Quant.Recurrence

namespace Q484.Quant

open Filter MvPolynomial Asymptotics

/-- From a failure of the measure to one sequence working at every
auxiliary precision of the required logarithmic growth. -/
theorem failure_precision {ι : Type*} [Fintype ι] (r u : ℕ) {k E : ℝ}
    (hk : 0 < k) (he : k ^ (u - 1) * ((u - 1).factorial : ℝ) < E)
    (F : MvPolynomial ι ℤ → ℝ)
    (hF : ∀ f : MvPolynomial ι ℤ, f ≠ 0 → f.totalDegree ≤ r → 0 < F f)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ f : MvPolynomial ι ℤ,
      f ≠ 0 → f.totalDegree ≤ r → ∀ H : ℝ, 2 ≤ H →
      (∀ m, |(f.coeff m : ℝ)| ≤ H) →
      -Real.log (F f) ≤ (2 : ℝ) ^ (c * Real.log H ^ E)) :
    ∃ (θ ε : ℝ) (f : ℕ → MvPolynomial ι ℤ),
      0 < θ ∧ θ < 1 ∧ 0 < ε ∧
      ((1 + θ) * k + ε) ^ (u - 1) * ((u - 1).factorial : ℝ) < E ∧
      Tendsto (fun n => coeffHeight (f n)) atTop atTop ∧
      (∀ n, f n ≠ 0 ∧ (f n).totalDegree ≤ r) ∧
      ∀ (P A : ℕ → ℝ) (B : ℝ), 0 < B →
        (∀ᶠ n in atTop, 0 < P n) →
        (fun n => Real.log (P n)) =O[atTop]
          (fun n => Real.log (coeffHeight (f n)) ^
            (((1 + θ) * k + ε) ^ (u - 1) * ((u - 1).factorial : ℝ))) →
        (∀ᶠ n in atTop, 0 < A n ∧ Real.log (A n) ≤ B * Real.log (coeffHeight (f n))) →
        ∀ᶠ n in atTop, F (f n) * A n ≤ (2 : ℝ) ^ (-40 * P n) := by
  have hfac : 0 < ((u - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨θ,ε,ht,ht',hg,hgap⟩ := exists_precision_parameters (u := u) he
  obtain ⟨f,hf,hbad⟩ := integral_countersequence r
    ((mul_pos (pow_pos hk _) hfac).trans he).le (fun f => -Real.log (F f)) h
  refine ⟨θ,ε,f,ht,ht',hg,hgap,hf,fun n => ⟨(hbad n).1,(hbad n).2.1⟩,?_⟩
  intro P A B hB hP hlog hA
  apply quotient_accuracy (F := fun n => F (f n)) hf (by positivity) hgap
    hP hlog B hB hA
  exact Eventually.of_forall fun n =>
    ⟨hF _ (hbad n).1 (hbad n).2.1, (hbad n).2.2.2⟩

end Q484.Quant
