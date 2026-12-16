import Q484.Signed.CMMarkWeightedProduct

namespace Q484.Signed
open Q484.HeightGrid MvPolynomial

variable {I J F K X : Type} [Field F] [NumberField F] [NormedField K] [DecidableEq X]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K}
    {R : MarkParam I J → ℝ} {base N factor cut d p u v : ℕ}
    {rank : X → ℕ} {A B : ℝ} {z : K}

theorem cm_mark_weighted_scalar
    (h0 : MatrixExpansion c φ R base N factor cut d p A (Matrix.of fun _ _ : Unit => z))
    (ha : 0 ≤ A) (hb₀ : 0 ≤ B) :
    CMMarkWeighted c φ R base N factor cut rank d p A u v B (z • (1 : Matrix X X K)) := by
  constructor
  · intro i j h
    have hij : i ≠ j := fun e => (ne_of_lt h) (congrArg rank e)
    simp [Matrix.one_apply, hij]
  · intro i j _
    by_cases hij : i = j
    · subst j
      simpa [Matrix.one_apply] using h0
    · simp only [Matrix.smul_apply, Matrix.one_apply, if_neg hij, smul_zero]
      exact cm_mark_zero_entry (mul_nonneg ha (pow_nonneg hb₀ _))

end Q484.Signed
