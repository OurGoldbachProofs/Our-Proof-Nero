import Q484.Quant.Maximum

namespace Q484.Quant
open MvPolynomial

variable {ι M : Type} [Fintype ι] [NormedField M] [CharZero M] [IsUltrametricDist M]

/-- Theorem 5.2 at the attained maximum coefficient modulus. -/
def ExactHeightMeasure (z : ι → M) (r : ℕ) (E : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ f : MvPolynomial ι ℤ, f ≠ 0 → f.totalDegree ≤ r →
    ∀ H : ℝ, 2 ≤ H → (∃ m, |(f.coeff m : ℝ)| = H) →
    (∀ m, |(f.coeff m : ℝ)| ≤ H) →
    0 < ‖eval z (MvPolynomial.map (algebraMap ℤ M) f)‖ ∧
    -Real.log ‖eval z (MvPolynomial.map (algebraMap ℤ M) f)‖ ≤
      (2 : ℝ) ^ (c * Real.log H ^ E)

/-- Doubling the polynomial covers height one and costs a factor of 2^E
in the constant. The ultrametric bound works also at the prime two. -/
theorem exactHeightMeasure_iff_integral {z : ι → M} {r : ℕ} {E : ℝ} (he : 0 ≤ E) :
    ExactHeightMeasure z r E ↔ IntegralMeasure z r E := by
  constructor
  · rintro ⟨c, hc, bound⟩
    exact integral_of_maximum z he hc bound
  · rintro ⟨c, hc, bound⟩
    exact ⟨c, hc, fun f hf hd H hH _ hcoeff => bound f hf hd H hH hcoeff⟩

/-- Corollary 5.3 uses the exponent threshold at degree d*r. -/
theorem ExactHeightMeasure.toField [Nonempty ι] {z : ι → M} {r d : ℕ} {E : ℝ}
    (h : ExactHeightMeasure z (d*r) E)
    (he : criticalExponent (Fintype.card ι) (d*r) < E) : FieldMeasure z r d E := by
  have hE : 0 < E := lt_of_le_of_lt (by unfold criticalExponent; positivity) he
  classical
  exact IntegralMeasure.toField ((exactHeightMeasure_iff_integral hE.le).mp h) hE

end Q484.Quant


