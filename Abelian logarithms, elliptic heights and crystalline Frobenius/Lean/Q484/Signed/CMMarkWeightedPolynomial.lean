import Q484.Signed.CMMarkWeightedWord
import Q484.Signed.CMMarkPolynomial

namespace Q484.Signed
open Q484.HeightGrid MvPolynomial

variable {I J V F K X : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Fintype X] [DecidableEq X]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut d e j k u v : ℕ} {rank : X → ℕ} {A B C : ℝ}

theorem cm_mark_weighted_polynomial (q : MvPolynomial V F) (σ : F →+* K)
    (M : V → Matrix X X K)
    (hM : ∀ x, CMMarkWeighted c φ R base N factor cut rank d j A u v B (M x))
    (hσ : ∀ m ∈ q.support, CMMarkWeighted c φ R base N factor cut rank e k C u v B
      (σ (q.coeff m) • (1 : Matrix X X K)))
    (hR : ∀ i, 0 ≤ R i) (hA : 1 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    CMMarkWeighted c φ R base N factor cut rank (q.totalDegree*d+e) (q.totalDegree*j+k)
      (A^q.totalDegree*C) u v B
      (∑ m ∈ q.support, σ (q.coeff m) • ((cmLetterList m).map M).prod) := by
  classical
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  rw [← Finset.sum_attach]
  refine CMMarkWeighted.sum q.support.attach ?_ (by positivity) hB
  intro m
  have hm := cmLetterList_length q m.val m.property
  have hw := CMMarkWeighted.word hM (hσ m.val m.property) hR hA0 hC hB (cmLetterList m.val)
  rw [Matrix.mul_smul, Matrix.mul_one] at hw
  exact hw.mono (Nat.add_le_add_right (Nat.mul_le_mul_right d hm) e)
    (Nat.add_le_add_right (Nat.mul_le_mul_right j hm) k)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hm) hC) hB

end Q484.Signed
