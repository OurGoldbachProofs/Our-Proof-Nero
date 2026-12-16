import Q484.HeightGrid.MarkReindex
import Q484.HeightGrid.MarkWeighted
import Q484.Tensor.SliceMatrix

namespace Q484.HeightGrid
open MvPolynomial Q484.Tensor
open scoped Classical
noncomputable section
variable {I J F K X Y L W : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut d e p q : ℕ} {A B : ℝ}

theorem MatrixExpansion.stack {M : W → Matrix X Y K}
    (hp : ∀ w, MatrixExpansion c φ R base N factor cut d p A (M w)) :
    MatrixExpansion c φ R base N factor cut d p A
      (Matrix.of fun i : W × X => fun j => M i.1 i.2 j) := by
  choose T Q hs hQ hg hd hi using hp
  let S := fun i j (w : W) => Q w i j
  refine ⟨Σ w, T w, fun i j => MarkSeries.tagged (T := T) (S i.2 j) i.1,?_,?_,?_,?_,?_⟩
  · intro i j
    simp only [MarkSeries.tagged_layer]
    exact hs i.1 i.2 j
  · intro i j h
    rw [MarkSeries.tagged_layer]
    exact hQ i.1 i.2 j h
  · intro i j h
    exact MarkSeries.tagged_gauss (T := T) (S i.2 j) i.1 φ R (hg i.1 i.2 j h)
  · intro i j h hh
    exact MarkSeries.tagged_degree (T := T) (S i.2 j) i.1 (hd i.1 i.2 j h hh)
  · intro i j
    exact MarkSeries.tagged_integral (T := T) (S i.2 j) i.1 (hi i.1 i.2 j)

theorem MatrixExpansion.slice [Fintype X] [DecidableEq X]
    {ops : L → Matrix X X K} {out : Matrix Y X K} {input : Matrix X Y K}
    (words : W → List L) (length : ℕ) (hl : ∀ w, (words w).length ≤ length)
    (hp : ∀ l, MatrixExpansion c φ R base N factor cut d p A (ops l))
    (ho : MatrixExpansion c φ R base N factor cut e q B out)
    (hi : MatrixExpansion c φ R base N factor cut e q B input)
    (hR : ∀ i, 0 ≤ R i) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    MatrixExpansion c φ R base N factor cut (e+(length*d+e)) (q+(length*p+q))
      (B*(A^length*B)) (sliceMatrix ops words out input) := by
  have hA' := zero_le_one.trans hA
  apply MatrixExpansion.stack (M := fun w => out * (((words w).map ops).prod * input))
  intro w
  have h := MatrixExpansion.word hp hi hR hA' hB (words w)
  exact ho.mul (h.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hl w)) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hl w)) _)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (hl w)) hB)) hR hB (by positivity)

end
end Q484.HeightGrid
