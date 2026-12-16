import Q484.HeightGrid.MarkCombine
import Q484.Signed.CMMarkPolynomial

namespace Q484.Signed
open Q484.HeightGrid MvPolynomial

variable {I J V F K X : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Fintype X] [DecidableEq X]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut d e j k : ℕ} {A B : ℝ}

theorem cm_mark_polynomial_expand (q : MvPolynomial V F) (σ : F →+* K)
    (M : V → Matrix X X K)
    (hM : ∀ v, MatrixExpansion c φ R base N factor cut d j A (M v))
    (hσ : ∀ m ∈ q.support, MatrixExpansion c φ R base N factor cut e k B
      (σ (q.coeff m) • (1 : Matrix X X K)))
    (hR : ∀ i, 0 ≤ R i) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    MatrixExpansion c φ R base N factor cut (q.totalDegree*d+e) (q.totalDegree*j+k)
      (A^q.totalDegree*B)
      (∑ m ∈ q.support, σ (q.coeff m) • ((cmLetterList m).map M).prod) := by
  classical
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  rw [← Finset.sum_attach]
  refine MatrixExpansion.sum q.support.attach ?_ (by positivity)
  intro m
  have hm := cmLetterList_length q m.val m.property
  have hw := MatrixExpansion.word hM (hσ m.val m.property) hR hA0 hB (cmLetterList m.val)
  rw [Matrix.mul_smul, Matrix.mul_one] at hw
  exact hw.mono (Nat.add_le_add_right (Nat.mul_le_mul_right d hm) e)
    (Nat.add_le_add_right (Nat.mul_le_mul_right j hm) k)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hm) hB)

end Q484.Signed
