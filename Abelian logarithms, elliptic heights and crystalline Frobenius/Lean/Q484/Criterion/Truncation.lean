import Q484.Spectral.LaurentError

namespace Q484.Criterion

open Polynomial Q484.Spectral

noncomputable def shiftedLaurent (s : Finset ℤ) (c : ℤ → ℤ) (shift : ℕ) : ℂ[X] :=
  ∑ i ∈ s, monomial (i + (shift : ℤ)).toNat (c i : ℂ)

/-- The same finite window of exponents is used in every entry. -/
noncomputable def truncationFunctional (window : Finset ℤ) (shift m : ℕ) :
    ℂ[X] →ₗ[ℂ] ℂ where
  toFun p := ∑ i ∈ window.filter (fun i => -(m : ℤ) ≤ i),
    p.coeff (i + (shift : ℤ)).toNat * (((2 : ℝ) ^ i : ℝ) : ℂ)
  map_add' := by
    intro p q
    simp only [coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro a p
    simp only [Polynomial.smul_eq_C_mul, coeff_C_mul, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem truncation_shifted (window s : Finset ℤ) (c : ℤ → ℤ) (shift m : ℕ)
    (hs : s ⊆ window) (hw : ∀ i ∈ window, -(shift : ℤ) ≤ i) :
    (dyadicTrunc s c m : ℂ) =
      truncationFunctional window shift m (shiftedLaurent s c shift) := by
  unfold shiftedLaurent
  rw [map_sum, dyadicTrunc, Finset.sum_filter, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := hw i (hs hi)
  change _ = ∑ j ∈ window.filter (fun j => -(m : ℤ) ≤ j),
    (monomial (i + (shift : ℤ)).toNat (c i : ℂ)).coeff (j + (shift : ℤ)).toNat *
      (((2 : ℝ) ^ j : ℝ) : ℂ)
  rw [Finset.sum_filter, Finset.sum_eq_single_of_mem i (hs hi)]
  · by_cases h : -(m : ℤ) ≤ i <;> simp [h, coeff_monomial]
  · intro j hj hji
    have hj' := hw j hj
    have hne : (i + (shift : ℤ)).toNat ≠ (j + (shift : ℤ)).toNat := by omega
    simp [coeff_monomial, Ne.symm hne]

/-- Pointwise input hZ of modelAssembly for an arbitrary output indexing. -/
theorem modelTruncation {J X : Type*} (coord : J → X)
    (window : Finset ℤ) (s : X → Finset ℤ) (c : X → ℤ → ℤ) (shift m : ℕ)
    (hs : ∀ x, s x ⊆ window) (hw : ∀ i ∈ window, -(shift : ℤ) ≤ i)
    (Z : J → ℝ) (hZ : Z = fun j => dyadicTrunc (s (coord j)) (c (coord j)) m) :
    ∀ j, (Z j : ℂ) = truncationFunctional window shift m
      (shiftedLaurent (s (coord j)) (c (coord j)) shift) := by
  subst Z
  intro j
  exact truncation_shifted _ _ _ _ _ (hs (coord j)) hw

end Q484.Criterion
