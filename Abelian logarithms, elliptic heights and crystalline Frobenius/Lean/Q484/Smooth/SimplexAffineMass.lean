import Q484.Smooth.SimplexAffine
import Q484.Smooth.SimplexMass

namespace Q484.Smooth

open MvPolynomial

variable {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (b : ι → ℂ)

theorem simplexAffineVar_mass {B : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ B)
    (hb : ∀ i, ‖b i‖ ≤ B) (i : ι) :
    simplexMass (simplexAffineVar A b i) ≤ (Fintype.card ι : ℝ) * B + B := by
  unfold simplexAffineVar
  refine (simplexMass_add _ _).trans (add_le_add ?_ ((simplexMass_C (ι := ι) _).trans (hb i)))
  refine (simplexMass_sum _ _).trans ?_
  calc
    _ ≤ ∑ _j : ι, B := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine (simplexMass_mul _ _).trans ?_
      exact (mul_le_of_le_one_right (simplexMass_nonneg _) (simplexMass_X j)).trans
        ((simplexMass_C (ι := ι) _).trans (hA i j))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem simplexAffine_mass (p : MvPolynomial ι ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ i j, ‖A i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) :
    simplexMass (simplexAffine A b p) ≤
      simplexMass p * ((Fintype.card ι : ℝ) * B + B + 1)^p.totalDegree := by
  rw [simplexAffine_expand]
  refine (simplexMass_sum _ _).trans ?_
  conv_rhs => unfold simplexMass
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd => ?_
  refine (simplexMass_mul _ _).trans
    (mul_le_mul (simplexMass_C (ι := ι) _) ?_ (simplexMass_nonneg _) (norm_nonneg _))
  refine (simplexMass_prod _ _).trans ?_
  let H := (Fintype.card ι : ℝ) * B + B + 1
  have hH : 1 ≤ H := by unfold H; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) hB]
  calc
    _ ≤ ∏ j ∈ d.support, H ^ d j := by
      refine Finset.prod_le_prod₀ (fun j _ => simplexMass_nonneg _) fun j _ => ?_
      refine (simplexMass_pow _ _).trans (pow_le_pow_left₀ (simplexMass_nonneg _) ?_ _)
      exact (simplexAffineVar_mass A b hA hb j).trans (le_add_of_nonneg_right zero_le_one)
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hH (le_totalDegree hd)

end Q484.Smooth


