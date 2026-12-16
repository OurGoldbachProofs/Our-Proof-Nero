import Q484.Smooth.IdealNorm
import Q484.Smooth.SimplexMass

namespace Q484.PositiveSection
open Q484.Smooth MvPolynomial
open scoped NumberField

set_option maxHeartbeats 1400000

theorem movingMaskCorr {F R I S V : Type*} [Field F] [NumberField F] [Fintype I]
    (Apoly : Matrix R I (MvPolynomial V F)) (corr : Matrix I S F)
    {D E : Ideal (𝓞 F)} {B H : ℝ} {d : ℕ}
    (hD : ∀ i k a, IdealClears D ((Apoly i k).coeff a))
    (hB : ∀ (τ : F →+* ℂ) i k, simplexMass (MvPolynomial.map τ (Apoly i k)) ≤ B)
    (hd : ∀ i k, (Apoly i k).totalDegree ≤ d)
    (hE : ∀ k j, IdealClears E (corr k j))
    (hH : ∀ (τ : F →+* ℂ) k j, ‖τ (corr k j)‖ ≤ H) :
    (∀ i j a, IdealClears (D * E)
      (((Apoly * corr.map (C : F →+* MvPolynomial V F)) i j).coeff a)) ∧
    (∀ (τ : F →+* ℂ) i j, simplexMass (MvPolynomial.map τ
      ((Apoly * corr.map (C : F →+* MvPolynomial V F)) i j)) ≤ Fintype.card I * B * H) ∧
    (∀ i j, ((Apoly * corr.map (C : F →+* MvPolynomial V F)) i j).totalDegree ≤ d) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i j a
    rw [Matrix.mul_apply, MvPolynomial.coeff_sum]
    refine IdealClears.sum fun k _ => ?_
    rw [Matrix.map_apply, mul_comm (Apoly i k), coeff_C_mul, mul_comm (corr k j)]
    exact (hD i k a).mul (hE k j)
  · intro τ i j
    rw [Matrix.mul_apply, map_sum]
    refine (simplexMass_sum _ _).trans ?_
    calc
      _ ≤ ∑ _k : I, B * H := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Matrix.map_apply, map_mul, MvPolynomial.map_C]
        exact (simplexMass_mul _ _).trans
          (mul_le_mul (hB τ i k) ((simplexMass_C _).trans (hH τ k j))
            (simplexMass_nonneg _) ((simplexMass_nonneg _).trans (hB τ i k)))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  · intro i j
    rw [Matrix.mul_apply]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    rw [Matrix.map_apply]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, add_zero]; exact hd i k)

#print axioms movingMaskCorr
end Q484.PositiveSection
