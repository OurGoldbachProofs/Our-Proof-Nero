import Q484.Signed.CMMarkWeightedRaw
import Q484.Signed.CMMarkJetErrorPolynomial

namespace Q484.Signed
open Q484.Local Q484.Readout Q484.Arch Q484.HeightGrid MvPolynomial
open scoped Classical

variable {F K V Λ Y : Type} [Field F] [NormedField K] [IsUltrametricDist K] [DecidableEq Λ]
    {l n : ℕ} {A B W δ : ℝ}

theorem cm_mark_raw_error (σ : F →+* K) (S : Finset (Fin l → ℕ))
    (hS : ∀ i ∈ S, ∀ j, j ≤ i → j ∈ S)
    (idx : Y ≃ Λ × ↥S) (π : Equiv.Perm Λ)
    (q : MvPolynomial V F) (a b : Λ → V → (Fin l → ℕ) → K)
    (hM : ∀ i x, CMJetError (fun t : ↥S => ∑ k, t.val k) A W δ
      (cmJetMatrix S (a i x)) (cmJetMatrix S (b i x)))
    (hq : ∀ m ∈ q.support, ‖σ (q.coeff m)‖ ≤ B)
    (hn : ∀ t ∈ S, (∑ k, t k) ≤ n) (hw : 1 ≤ W)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (y x : Y) :
    ‖shiftedJet S idx π (fun i => letterCoeff (MvPolynomial.map σ q) (a i)) y x -
      shiftedJet S idx π (fun i => letterCoeff (MvPolynomial.map σ q) (b i)) y x‖ ≤
        A^q.totalDegree*B*W^n*δ := by
  have h (i : Λ) : CMJetError (fun t : ↥S => ∑ k, t.val k) (A^q.totalDegree*B) W δ
      (cmJetMatrix S (letterCoeff (MvPolynomial.map σ q) (a i)))
      (cmJetMatrix S (letterCoeff (MvPolynomial.map σ q) (b i))) := by
    rw [cmJetMatrix_letterCoeff S hS, cmJetMatrix_letterCoeff S hS,
      support_map_of_injective q σ.injective]
    simp only [MvPolynomial.coeff_map]
    exact cm_mark_jet_error_polynomial q σ (fun x => cmJetMatrix S (a i x))
      (fun x => cmJetMatrix S (b i x)) (hM i) hq hA hB (zero_le_one.trans hw) hδ
  by_cases he : (idx y).1 = π (idx x).1
  · have e := (h (idx x).1).error (idx y).2 (idx x).2
    simp only [cmJetMatrix, Matrix.of_apply] at e
    simp only [shiftedJet, Matrix.of_apply, he, true_and]
    refine e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hw ?_) (by positivity)) hδ)
    exact (Nat.sub_le _ _).trans (hn _ (idx y).2.property)
  · simp only [shiftedJet, Matrix.of_apply, he, false_and, ite_false, sub_zero, norm_zero]
    positivity

end Q484.Signed
