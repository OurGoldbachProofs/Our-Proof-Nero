import Q484.Readout.HomogenizeRadix

namespace Q484.Readout
open Polynomial

private def integralCoeffs (p : ℂ[X]) : Prop :=
  ∀ n, ∃ a : ℤ, p.coeff n = (a : ℂ)

private theorem integral_mul {p q : ℂ[X]} (hp : integralCoeffs p)
    (hq : integralCoeffs q) : integralCoeffs (p*q) := by
  intro n
  unfold integralCoeffs at hp hq
  choose a ha using hp
  choose b hb using hq
  have aux (s : Finset (ℕ × ℕ)) :
      ∃ z : ℤ, (∑ x ∈ s, p.coeff x.1 * q.coeff x.2) = (z : ℂ) := by
    refine ⟨∑ x ∈ s, a x.1 * b x.2, ?_⟩
    simp only [ha, hb, Int.cast_sum, Int.cast_mul]
  rw [coeff_mul]
  exact aux _

private theorem integral_prod {α : Type*} (s : Finset α) (f : α → ℂ[X])
    (h : ∀ i, integralCoeffs (f i)) : integralCoeffs (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    intro n
    exact ⟨(1 : ℤ[X]).coeff n, by simp [coeff_one]⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact integral_mul (h i) ih

private theorem integral_pow {p : ℂ[X]} (hp : integralCoeffs p) (m : ℕ) :
    integralCoeffs (p^m) := by
  simpa using integral_prod (Finset.range m) (fun _ => p) (fun _ => hp)

/-- Lines 4792–4808. Clearing the negative powers preserves integral coefficients. -/
theorem shiftedNetwork_integer {σ : Type*} (P : MvPolynomial σ ℤ) (d r : ℕ)
    (digit : σ → ℂ[X]) (h : ∀ i n, ∃ a : ℤ, (digit i).coeff n = (a : ℂ)) :
    ∀ n, ∃ a : ℤ, (shiftedNetwork P d r digit).coeff n = (a : ℂ) := by
  classical
  have sumInt (s : Finset (σ →₀ ℕ)) (f : (σ →₀ ℕ) → ℂ[X])
      (hf : ∀ i, integralCoeffs (f i)) : integralCoeffs (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => exact fun n => ⟨0, by simp⟩
    | @insert i s hi ih =>
      intro n
      obtain ⟨a, ha⟩ := hf i n
      obtain ⟨b, hb⟩ := ih n
      exact ⟨a+b, by rw [Finset.sum_insert hi, coeff_add, ha, hb, Int.cast_add]⟩
  change integralCoeffs (shiftedNetwork P d r digit)
  unfold shiftedNetwork
  apply sumInt
  intro e
  apply integral_mul
  · apply integral_mul
    · intro n
      refine ⟨(C (P.coeff e) : ℤ[X]).coeff n, ?_⟩
      rw [coeff_C, coeff_C]
      split <;> simp
    · apply integral_pow
      intro n
      exact ⟨(X : ℤ[X]).coeff n, by simp [coeff_X]⟩
  · unfold Finsupp.prod
    apply integral_prod
    intro i
    exact integral_pow (h i) _

end Q484.Readout
