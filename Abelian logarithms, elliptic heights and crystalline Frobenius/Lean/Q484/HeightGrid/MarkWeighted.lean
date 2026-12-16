import Q484.HeightGrid.MarkCombine
namespace Q484.HeightGrid
open MvPolynomial
open scoped Classical
noncomputable section
variable {I J F K X Y L : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut d e p q : ℕ} {A B : ℝ}


theorem MatrixExpansion.add {M D : Matrix X Y K}
    (hp : MatrixExpansion c φ R base N factor cut d p A M)
    (hq : MatrixExpansion c φ R base N factor cut d p A D)
    (hA : 0 ≤ A) : MatrixExpansion c φ R base N factor cut d p A (M+D) := by
  have h : ∀ b : Bool, MatrixExpansion c φ R base N factor cut d p A (if b then M else D) := by
    intro b
    cases b
    · exact hq
    · exact hp
  simpa [Fintype.sum_bool, add_comm] using MatrixExpansion.sum Finset.univ h hA

theorem MatrixExpansion.weighted [Fintype X] [DecidableEq X]
    {M : L → Matrix X X K} (s : Finset ℕ) (a : ℕ → K) (digits : ℕ → List L)
    (corr : Matrix X X K) (length : ℕ)
    (hp : ∀ l, MatrixExpansion c φ R base N factor cut d p A (M l))
    (hw : ∀ i ∈ s, MatrixExpansion c φ R base N factor cut e q B (a i • (1 : Matrix X X K)))
    (hc : MatrixExpansion c φ R base N factor cut (length*d+e) (length*p+q) (A^length*B) corr)
    (hl : ∀ i ∈ s, (digits i).length ≤ length)
    (hR : ∀ i, 0 ≤ R i) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    MatrixExpansion c φ R base N factor cut (length*d+e) (length*p+q) (A^length*B)
      ((∑ i ∈ s, a i • ((digits i).map M).prod) + corr) := by
  have hA' : 0 ≤ A := zero_le_one.trans hA
  apply MatrixExpansion.add _ hc (by positivity)
  have ht (i : ↥s) : MatrixExpansion c φ R base N factor cut (length*d+e) (length*p+q)
      (A^length*B) (a i.val • ((digits i.val).map M).prod) := by
    have h := MatrixExpansion.word hp (hw i.val i.property) hR hA' hB (digits i.val)
    rw [Matrix.mul_smul, Matrix.mul_one] at h
    exact h.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hl _ i.property)) _)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hl _ i.property)) _)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (hl _ i.property)) hB)
  rw [← Finset.sum_attach]
  exact MatrixExpansion.sum s.attach ht (by positivity)

end
end Q484.HeightGrid
