import Q484.Signed.CMMarkGeometricJet

namespace Q484.Signed
open Q484.HeightGrid MvPolynomial

variable {I J F K : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut d p : ℕ} {A : ℝ} {z a : K}

theorem cmMarkScalarProduct
    (hz : MatrixExpansion c φ R base N factor cut 0 0 1 (Matrix.of fun _ _ : Unit => z))
    (ha : MatrixExpansion c φ R base N factor cut d p A (Matrix.of fun _ _ : Unit => a))
    (hR : ∀ i, 0 ≤ R i) (hA : 0 ≤ A) :
    MatrixExpansion c φ R base N factor cut d p A (Matrix.of fun _ _ : Unit => -z * a) := by
  have he : -(Matrix.of (fun _ _ : Unit => z) * Matrix.of (fun _ _ : Unit => a)) =
      Matrix.of (fun _ _ : Unit => -z * a) := by
    ext i j
    simp [Matrix.mul_apply]
  have h := cmExpansion_neg (hz.mul ha hR zero_le_one hA)
  rwa [he, zero_add, zero_add, one_mul] at h

end Q484.Signed
