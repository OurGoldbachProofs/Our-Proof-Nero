import Q484.Readout.HomogenizeRadix

namespace Q484.Readout
open Polynomial

private def gaussianScalars : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * Complex.I}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a*c-b*d,a*d+b*c,?_⟩
    push_cast
    linear_combination (b : ℂ) * (d : ℂ) * Complex.I_sq

private def gaussianPolynomials : Subring ℂ[X] where
  carrier := {p | ∀ n, p.coeff n ∈ gaussianScalars}
  zero_mem' := by intro n; simp
  one_mem' := by intro n; rw [coeff_one]; split <;> simp
  add_mem' := by
    intro p q hp hq n
    rw [coeff_add]
    exact gaussianScalars.add_mem (hp n) (hq n)
  neg_mem' := by
    intro p hp n
    rw [coeff_neg]
    exact gaussianScalars.neg_mem (hp n)
  mul_mem' := by
    intro p q hp hq n
    rw [coeff_mul]
    exact gaussianScalars.sum_mem fun i _ => gaussianScalars.mul_mem (hp i.1) (hq i.2)

/-- Lines 4792–4808, before the conjugation symmetry is used. -/
theorem shiftedNetwork_gaussian {σ : Type*} (P : MvPolynomial σ ℤ) (d r : ℕ)
    (digit : σ → ℂ[X])
    (h : ∀ i n, ∃ a b : ℤ, (digit i).coeff n = (a : ℂ) + (b : ℂ) * Complex.I) :
    ∀ n, ∃ a b : ℤ, (shiftedNetwork P d r digit).coeff n =
      (a : ℂ) + (b : ℂ) * Complex.I := by
  change shiftedNetwork P d r digit ∈ gaussianPolynomials
  unfold shiftedNetwork
  apply gaussianPolynomials.sum_mem
  intro e _
  apply gaussianPolynomials.mul_mem
  · apply gaussianPolynomials.mul_mem
    · intro n
      rw [coeff_C]
      split <;> simp
    · apply gaussianPolynomials.pow_mem
      intro n
      rw [coeff_X]
      split <;> simp
  · unfold Finsupp.prod
    apply gaussianPolynomials.prod_mem
    intro i _
    exact gaussianPolynomials.pow_mem (show digit i ∈ gaussianPolynomials from h i) _

end Q484.Readout
