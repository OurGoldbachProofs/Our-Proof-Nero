import Q484.Signed.CMMarkRightResidual
import Q484.HeightGrid.MarkWord

namespace Q484.Signed
open Q484.HeightGrid MvPolynomial

variable {I J F X K L : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Fintype X] [DecidableEq X]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K}
    {R : MarkParam I J → ℝ} {base N factor cut d e p q : ℕ} {A B δ : ℝ}

theorem cm_mark_letter_correct (σ : F →+* K) (letters : L → Matrix X X F)
    (corr : Matrix X X F) (hR : ∀ i, 0 ≤ R i) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (model : ∀ l, ∃ D : Matrix X X K, MatrixExpansion c φ R base N factor cut d p A D ∧
       ∀ i j, ‖σ (letters l i j) - D i j‖ ≤ δ)
    (hc : MatrixExpansion c φ R base N factor cut e q B (corr.map σ))
    (bound : ∀ i j, ‖σ (corr i j)‖ ≤ B) :
    ∃ M : L → Matrix X X K,
      (∀ l, MatrixExpansion c φ R base N factor cut (d+e) (p+q) (A*B) (M l)) ∧
      ∀ l i j, ‖σ ((letters l * corr) i j) - M l i j‖ ≤ δ * B := by
  choose D hd err using model
  exact ⟨fun l => D l * corr.map σ, fun l => (hd l).mul hc hR hA hB,
    fun l => cm_mark_right_residual (letters l) σ (D l) corr (err l) bound⟩

end Q484.Signed
