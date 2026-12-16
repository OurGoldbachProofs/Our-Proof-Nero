import Q484.Signed.CMMarkWeightedProduct
import Q484.Signed.CMMarkConvolution
import Q484.HeightGrid.MarkCombine

namespace Q484.Signed
open Q484.HeightGrid MvPolynomial
open scoped Classical

variable {F K I J : Type} [Field F] [NumberField F] [NormedField K]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut deg j d u v : ℕ} {A B : ℝ}

theorem cm_mark_weighted_jet (S : Finset (Fin d → ℕ))
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (a : (Fin d → ℕ) → K) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ t ∈ S, MatrixExpansion c φ R base N factor cut
      (deg + u * ∑ i, t i) (j + v * ∑ i, t i) (A * B^(∑ i, t i))
      (Matrix.of fun (_ _ : Unit) => a t)) :
    CMMarkWeighted c φ R base N factor cut (fun r : ↥S => ∑ i, r.val i)
      deg j A u v B (cmJetMatrix S a) := by
  constructor
  · intro r s hlt
    have hn : ¬ s.val ≤ r.val := fun e =>
      (not_le.mpr hlt) (Finset.sum_le_sum (fun i _ => e i))
    simp only [cmJetMatrix, Matrix.of_apply, ite_eq_right hn]
  · intro r s _
    by_cases he : s.val ≤ r.val
    · have hs : (∑ i, (r.val - s.val) i) = (∑ i, r.val i) - ∑ i, s.val i := by
        apply Eq.symm
        apply Nat.sub_eq_of_eq_add
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => (Nat.sub_add_cancel (he i)).symm)
      have b := h (r.val-s.val) (hS _ r.property _ tsub_le_self)
      rw [hs] at b
      simpa only [cmJetMatrix,Matrix.of_apply,ite_eq_left he] using b
    · simp only [cmJetMatrix, Matrix.of_apply, ite_eq_right he]
      exact cm_mark_zero_entry (mul_nonneg ha (pow_nonneg hb _))

end Q484.Signed
