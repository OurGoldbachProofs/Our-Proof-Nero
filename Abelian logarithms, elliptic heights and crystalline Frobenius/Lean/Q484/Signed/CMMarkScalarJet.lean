import Q484.Signed.CMMarkWeightedScalar
import Q484.Signed.CMMarkJetError

namespace Q484.Signed
open Q484.HeightGrid MvPolynomial

variable {I J F K X : Type} [Field F] [NumberField F] [NormedField K] [DecidableEq X]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K}
    {R : MarkParam I J → ℝ} {base N factor cut : ℕ}
    {A B δ : ℝ} {a t : K}

theorem cm_mark_scalar_jet_bound (rank : X → ℕ) (ha : ‖a‖ ≤ A) (hB : 0 ≤ B) :
    CMJetBound rank A B (a • (1 : Matrix X X K)) := by
  constructor
  · intro i j h
    have hij : i ≠ j := fun e => (ne_of_lt h) (congrArg rank e)
    simp [Matrix.one_apply, hij]
  · intro i j
    by_cases hij : i = j
    · subst j
      simpa [Matrix.one_apply] using ha
    · simp only [Matrix.smul_apply, Matrix.one_apply, ite_eq_right hij, smul_zero, norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans ha) (pow_nonneg hB _)

theorem cm_mark_scalar_jet_error (rank : X → ℕ) (ha : ‖a‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (he : ‖a-t‖ ≤ δ) (hB : 0 ≤ B) :
    CMJetError rank 1 B δ (a • (1 : Matrix X X K)) (t • (1 : Matrix X X K)) := by
  refine ⟨cm_mark_scalar_jet_bound rank ha hB, cm_mark_scalar_jet_bound rank ht hB, ?_⟩
  rw [← sub_smul, one_mul]
  exact cm_mark_scalar_jet_bound rank he hB

theorem cm_mark_scalar_jet (rank : X → ℕ)
    (h0 : MatrixExpansion c φ R base N factor cut 0 0 1 (Matrix.of fun _ _ : Unit => t))
    (ha : ‖a‖ ≤ 1) (ht : ‖t‖ ≤ 1) (he : ‖a-t‖ ≤ δ) (hB : 0 ≤ B) :
    CMMarkWeighted c φ R base N factor cut rank 0 0 1 0 1 B (t • (1 : Matrix X X K)) ∧
    CMJetError rank 1 B δ (a • (1 : Matrix X X K)) (t • (1 : Matrix X X K)) :=
  ⟨cm_mark_weighted_scalar h0 zero_le_one hB, cm_mark_scalar_jet_error rank ha ht he hB⟩

end Q484.Signed
