import Q484.HeightGrid.Contract

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix
noncomputable section

private def wordMatrix {S : Type} (k : ℕ) (A : Matrix S S ℂ) :
    Matrix (Fin k → S) (Fin k → S) ℂ :=
  Matrix.of fun x y => ∏ i, A (x i) (y i)

private theorem wordMatrix_cancel {S : Type} [Fintype S] [DecidableEq S]
    (k : ℕ) (A B : Matrix S S ℂ) (h : A * B = 1) :
    wordMatrix k A * wordMatrix k B = 1 := by
  ext x y : 1
  have hh : (wordMatrix k A * wordMatrix k B) x y = ∏ i, (A * B) (x i) (y i) := by
    change (∑ z : Fin k → S, (∏ i, A (x i) (z i)) * ∏ i, B (z i) (y i)) =
      ∏ i, ∑ j, A (x i) j * B j (y i)
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm
  rw [hh, h]
  by_cases he : x = y
  · subst y
    simp
  · rw [Matrix.one_apply_ne he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem tensorAction_cancel {S : Type} [Fintype S] [DecidableEq S]
    (k : ℕ) (A B : Matrix S S ℂ) (h : A * B = 1) (v : (Fin k → S) → ℂ) :
    tensorAction k A (tensorAction k B v) = v := by
  change wordMatrix k A *ᵥ (wordMatrix k B *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, wordMatrix_cancel k A B h, Matrix.one_mulVec]

variable {I J F : Type} [Field F] [CharZero F]
variable [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
  (σ : F →ₐ[ℚ] ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
  (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
  (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
  {L : ℕ} (x : MarkParam I J → Fin L)

include hU in
theorem contract_complex_site (A : Word I J r → MvPolynomial (MarkParam I J) F) :
    σ (eval (fun i => gridNode F (x i)) (contract row col r f a A)) =
    ∑ w, σ (eval (fun i => gridNode F (x i)) (A w)) *
      tensorAction (2*r)
        (U.det⁻¹ • (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)⁻¹)
        (markedSample r U (projectMarks (fullPoint a (some x))) -
          (aeval (projectMarks (fullPoint a (some x))) f / aeval (fun j => (a j : ℂ)) f) •
          markedSample r U (fun j => (a j : ℂ))) w := by
  let M := markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ
  have hM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (markedIncrementMatrix_unit row col (fullPoint a (some x)) n hn Ω U hτ)
  have h : (U.det⁻¹ • M⁻¹) * (U.det • M) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hτ, one_smul,
      Matrix.nonsing_inv_mul M hM]
  rw [← actual_complex row col r f a σ U n hn Ω hτ hU x,
    tensorAction_cancel (2*r) _ _ h, contract, map_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [map_mul, map_mul]

end
end Q484.HeightGrid

