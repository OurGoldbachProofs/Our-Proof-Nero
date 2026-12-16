import Q484.HeightGrid.MarkWeighted

namespace Q484.Signed
open Q484.HeightGrid MvPolynomial

variable {I J F K X Y Z : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [Fintype X] [DecidableEq X]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut d e f p q r : ℕ} {A B W : ℝ}
    {D : Matrix Z X K} {C : Matrix X Y K} {E : Matrix Z Y K}

theorem cmMarkSingleExpansion
    (hD : MatrixExpansion c φ R base N factor cut d p A D)
    (hC : MatrixExpansion c φ R base N factor cut e q B C)
    (hE : MatrixExpansion c φ R base N factor cut f r W E)
    (hR : ∀ i, 0 ≤ R i) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    MatrixExpansion c φ R base N factor cut (max (d+e) f) (max (p+q) r) (max (A*B) W)
      (D*C + E) := by
  exact MatrixExpansion.add
    ((hD.mul hC hR hA hB).mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _))
    (hE.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _))
    ((mul_nonneg hA hB).trans (le_max_left _ _))

theorem cmMarkSingleExpansion_constant
    (hD : MatrixExpansion c φ R base N factor cut d p A D)
    (hC : MatrixExpansion c φ R base N factor cut 0 0 B C)
    (hE : MatrixExpansion c φ R base N factor cut 0 0 W E)
    (hR : ∀ i, 0 ≤ R i) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    MatrixExpansion c φ R base N factor cut d p (max (A*B) W) (D*C + E) := by
  simpa using cmMarkSingleExpansion hD hC hE hR hA hB

theorem cmMarkSingleExpansion_uniform
    (hD : MatrixExpansion c φ R base N factor cut d p A D)
    (hC : MatrixExpansion c φ R base N factor cut e q B C)
    (hE : MatrixExpansion c φ R base N factor cut f r W E)
    (hR : ∀ i, 0 ≤ R i) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {deg jet : ℕ} {bound : ℝ} (hd : d+e ≤ deg) (hf : f ≤ deg)
    (hp : p+q ≤ jet) (hr : r ≤ jet) (hab : A*B ≤ bound) (hw : W ≤ bound) :
    MatrixExpansion c φ R base N factor cut deg jet bound (D*C + E) :=
  (cmMarkSingleExpansion hD hC hE hR hA hB).mono
    (max_le hd hf) (max_le hp hr) (max_le hab hw)

end Q484.Signed
