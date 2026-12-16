import Q473Plus.Exact.CauchyLine

namespace Q473Plus.Exact
open NormedSpace FormalMultilinearSeries
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

theorem expFirstTwo (Q : FormalMultilinearSeries ℚ_[p] ℚ_[p] A)
    (c : ℕ → A) (he : (expSeries ℚ_[p] A).comp Q = coefficientSeries ℚ_[p] c) :
    Q.coeff 1 = c 1 ∧ Q.coeff 2 + (2 : ℚ_[p])⁻¹ • Q.coeff 1 ^ 2 = c 2 := by
  constructor
  · rw [← coefficientSeries_coeff (K := ℚ_[p]) c 1,← he]
    change Q.coeff 1 = ((expSeries ℚ_[p] A).comp Q) 1 1
    rw [comp_coeff_one,expSeries_apply_eq]
    simp only [Nat.factorial_one,Nat.cast_one,inv_one,one_smul,pow_one]
    rfl
  · rw [← coefficientSeries_coeff (K := ℚ_[p]) c 2,← he]
    change _ = ((expSeries ℚ_[p] A).comp Q) 2 1
    have ne : Composition.single 2 (by decide) ≠ Composition.ones 2 := by
      intro h
      have e := congrArg Composition.length h
      simp at e
    have all : ({Composition.single 2 (by decide),Composition.ones 2} :
        Finset (Composition 2)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      simp [ne,composition_card]
    unfold FormalMultilinearSeries.comp
    rw [← all,Finset.sum_pair ne,ContinuousMultilinearMap.add_apply,
      FormalMultilinearSeries.compAlongComposition_apply,
      FormalMultilinearSeries.compAlongComposition_apply,
      applyComposition_single,applyComposition_ones]
    simp only [Pi.one_apply,expSeries_apply_eq]
    norm_num [Nat.factorial]

end Q473Plus.Exact
