import Q484.Signed.CMMarkWeightedJet
import Q484.Signed.CMMarkWeightedGeom
import Q484.Signed.CMMarkWeightedFull
import Q484.Signed.CMMarkNilpotent
import Q484.Signed.CMMarkJetSplit
import Q484.Signed.CMMarkGeometricJet

namespace Q484.Signed
open Q484.HeightGrid MvPolynomial
open scoped Classical

variable {F K I J : Type} [Field F] [NumberField F] [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K] [Nonempty (MarkParam I J)]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut deg j d u v : ℕ} {A B : ℝ}

theorem cm_mark_weighted_inverse (S : Finset (Fin d → ℕ))
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (a : (Fin d → ℕ) → K) (n : ℕ) (hn : ∀ r ∈ S, (∑ i, r i) ≤ n)
    (hz : a 0 ≠ 0) (ha : 0 ≤ A) (hb : 1 ≤ B) (hR : ∀ i, 0 ≤ R i)
    (h0 : MatrixExpansion c φ R base N factor cut deg j A
      ((a 0)⁻¹ • (1 : Matrix ↥S ↥S K)))
    (h : ∀ t ∈ S, t ≠ 0 → MatrixExpansion c φ R base N factor cut
      (u * ∑ i, t i) (v * ∑ i, t i) (B^(∑ i, t i))
      (Matrix.of fun (_ _ : Unit) => -(a 0)⁻¹ * a t)) :
    MatrixExpansion c φ R base N factor cut (u*n+deg) (v*n+j) (B^n*A)
      (cmJetMatrix S a)⁻¹ := by
  let b := fun t => if t = 0 then 0 else a t
  have hb₀ := zero_le_one.trans hb
  have hP : CMMarkWeighted c φ R base N factor cut (fun r : ↥S => ∑ i, r.val i)
      0 0 1 u v B ((-(a 0)⁻¹) • cmJetMatrix S b) := by
    rw [← cmJetMatrix_smul]
    apply cm_mark_weighted_jet S hS _ zero_le_one hb₀
    intro t ht
    by_cases he : t = 0
    · simp only [Pi.smul_apply, smul_eq_mul, b, if_pos he, mul_zero]
      exact cm_mark_zero_entry (by positivity)
    · simpa only [Pi.smul_apply, smul_eq_mul, b, if_neg he, zero_add, one_mul] using h t ht he
  have hi : (cmJetMatrix S a)⁻¹ = cmGeometricJet (cmJetMatrix S b) (a 0) n := by
    apply cmJetMatrix_inv
    rw [cmJetMatrix_split S a]
    exact (cmGeometricJet_inverse _ _ _ (cmJetMatrix_nilpotent S b n (by simp [b]) hn) hz).1
  rw [hi, cmGeometricJet, ← Finset.sum_mul]
  have hg := (hP.geom hR hb₀ n).full hb (fun t => hn t.val t.property)
  simp only [zero_add, one_mul] at hg
  exact hg.mul h0 hR (pow_nonneg hb₀ n) ha

end Q484.Signed
