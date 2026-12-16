import Mathlib

namespace Q484.Signed

open PowerSeries
open scoped Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

noncomputable def signedRowCoeff (n : ℕ) (v : ι → PowerSeries K) : ι → K :=
  fun i => coeff n (v i)

private theorem signed_product_coeff (f g : PowerSeries K) (n : ℕ)
    (h : ∀ k < n, coeff k f = 0) :
    coeff n (f * g) = coeff n f * constantCoeff g := by
  have hn : (n, 0) ∈ Finset.HasAntidiagonal.antidiagonal n := by simp
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single_of_mem (n, 0) hn]
  · simp only [coeff_zero_eq_constantCoeff]
  · rintro ⟨i, j⟩ hij hne
    have he : i + j = n := by simpa using hij
    have hi : i < n := by
      by_contra! hn
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    exact mul_eq_zero_of_left (h i hi) _

/-- §8, lines 3578–3592. Terms involving positive powers in the matrix
multiply coefficients below the first potentially nonzero degree. -/
theorem signed_row_coefficient (v : ι → PowerSeries K)
    (A : Matrix ι ι (PowerSeries K)) (n : ℕ)
    (h : ∀ k < n, signedRowCoeff k v = 0) :
    signedRowCoeff n (v ᵥ* A) = signedRowCoeff n v ᵥ* A.map constantCoeff := by
  funext j
  simp only [signedRowCoeff, Matrix.vecMul, dotProduct, map_sum, Matrix.map_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact signed_product_coeff (v i) (A i j) n (fun k hk => congrFun (h k hk) i)

theorem signed_row_vanishing (v : ι → PowerSeries K)
    (A : Matrix ι ι (PowerSeries K)) (hA : IsUnit (A.map constantCoeff)) (n : ℕ) :
    (∀ k < n, signedRowCoeff k v = 0) ↔
      (∀ k < n, signedRowCoeff k (v ᵥ* A) = 0) := by
  constructor
  · intro h k hk
    rw [signed_row_coefficient v A k (fun j hj => h j (hj.trans hk)), h k hk,
      Matrix.zero_vecMul]
  · intro h k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have e := h k hk
      rw [signed_row_coefficient v A k (fun j hj => ih j hj (hj.trans hk))] at e
      apply Matrix.vecMul_injective_of_isUnit hA
      change signedRowCoeff k v ᵥ* A.map constantCoeff = (0 : ι → K) ᵥ* A.map constantCoeff
      rw [Matrix.zero_vecMul]
      exact e

theorem signed_vector_comparison (v : ι → PowerSeries K)
    (A : Matrix ι ι (PowerSeries K)) (hA : IsUnit (A.map constantCoeff))
    (n : ℕ) (a : ι → K) :
    ((∀ k < n, signedRowCoeff k v = 0) ∧ signedRowCoeff n v = a) ↔
      ((∀ k < n, signedRowCoeff k (v ᵥ* A) = 0) ∧
        signedRowCoeff n (v ᵥ* A) = a ᵥ* A.map constantCoeff) := by
  rw [← signed_row_vanishing v A hA n]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨h, by rw [signed_row_coefficient v A n h, e]⟩
  · rintro ⟨h, e⟩
    rw [signed_row_coefficient v A n h] at e
    exact ⟨h, Matrix.vecMul_injective_of_isUnit hA e⟩

theorem signed_vector_order (v : ι → PowerSeries K)
    (A : Matrix ι ι (PowerSeries K)) (hA : IsUnit (A.map constantCoeff)) (n : ℕ) :
    ((∀ k < n, signedRowCoeff k v = 0) ∧ signedRowCoeff n v ≠ 0) ↔
      ((∀ k < n, signedRowCoeff k (v ᵥ* A) = 0) ∧ signedRowCoeff n (v ᵥ* A) ≠ 0) := by
  have e := signed_vector_comparison v A hA n 0
  rw [Matrix.zero_vecMul, ← signed_row_vanishing v A hA n] at e
  rw [← signed_row_vanishing v A hA n]
  tauto

end Q484.Signed
