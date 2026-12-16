import Q484.Signed.CMMarkScalarProduct
import Q484.Signed.CMMarkScalarDiagonal
import Q484.Signed.CMMarkWeightedInverse

namespace Q484.Signed
open Q484.HeightGrid MvPolynomial
open scoped Classical

variable {F K I J : Type} [Field F] [NumberField F] [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K] [Nonempty (MarkParam I J)]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut deg j d u v : ℕ} {A B : ℝ}

theorem cm_mark_inverse_of_entries (S : Finset (Fin d → ℕ))
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (a : (Fin d → ℕ) → K) (n : ℕ) (hn : ∀ r ∈ S, (∑ i, r i) ≤ n)
    (hz : a 0 ≠ 0) (hb : 1 ≤ B) (hR : ∀ i, 0 ≤ R i)
    (h0 : MatrixExpansion c φ R base N factor cut 0 0 1
      (Matrix.of fun (_ _ : Unit) => (a 0)⁻¹))
    (h : ∀ t ∈ S, t ≠ 0 → MatrixExpansion c φ R base N factor cut
      (u * ∑ i, t i) (v * ∑ i, t i) (B^(∑ i, t i))
      (Matrix.of fun (_ _ : Unit) => a t)) :
    MatrixExpansion c φ R base N factor cut (u*n) (v*n) (B^n)
      (cmJetMatrix S a)⁻¹ := by
  have e := cm_mark_weighted_inverse (u := u) (v := v) S hS a n hn hz zero_le_one hb hR
    (cm_mark_scalar_diagonal ↥S _ h0)
    (fun t ht hne => cmMarkScalarProduct h0 (h t ht hne) hR
      (pow_nonneg (zero_le_one.trans hb) _))
  simpa only [Nat.add_zero, mul_one] using e

end Q484.Signed
