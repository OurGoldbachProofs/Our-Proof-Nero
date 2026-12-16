import Mathlib

namespace Q484.Height
open PowerSeries
noncomputable section

def diag (F : PowerSeries (PowerSeries ℂ)) (s : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, s ^ ij.1 * coeff ij.2 (coeff ij.1 F)

theorem coeff_diag (F : PowerSeries (PowerSeries ℂ)) (s : ℂ) (n : ℕ) :
    coeff n (diag F s) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, s ^ ij.1 * coeff ij.2 (coeff ij.1 F) :=
  coeff_mk _ _

private def homogeneousSlice (F : PowerSeries (PowerSeries ℂ)) (n : ℕ) : Polynomial ℂ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, Polynomial.monomial ij.1 (coeff ij.2 (coeff ij.1 F))

private theorem eval_slice (F : PowerSeries (PowerSeries ℂ)) (s : ℂ) (n : ℕ) :
    (homogeneousSlice F n).eval s = coeff n (diag F s) := by
  rw [coeff_diag, homogeneousSlice, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, mul_comm]

private theorem coeff_slice (F : PowerSeries (PowerSeries ℂ)) (i j : ℕ) :
    (homogeneousSlice F (i + j)).coeff i = coeff j (coeff i F) := by
  rw [homogeneousSlice, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem (i,j)
    (by simp)]
  · simp [Polynomial.coeff_monomial]
  · rintro ⟨a,b⟩ hab hne
    have hab' : a + b = i + j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have ha : a ≠ i := by
      intro h
      exact hne (Prod.ext h (show b = j by omega))
    simp [Polynomial.coeff_monomial, ha, Ne.symm ha]

theorem diag_ext {F G : PowerSeries (PowerSeries ℂ)} (h : ∀ s, diag F s = diag G s) :
    F = G := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  have e : homogeneousSlice F (i+j) = homogeneousSlice G (i+j) := by
    apply Polynomial.funext
    intro s
    rw [eval_slice, eval_slice, h s]
  rw [← coeff_slice, ← coeff_slice G, e]

end
end Q484.Height
