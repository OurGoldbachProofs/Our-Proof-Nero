import Q484.Signed.CMMarkCoeffMap
import Q484.Signed.CMMarkWeightedPolynomial
import Q484.Signed.CMMarkWeightedFull
import Q484.Signed.CMMarkWeightedScalar
import Q484.Signed.CMMarkPolynomialExpand
import Q484.Signed.CMMarkShiftedJet

namespace Q484.Signed
open Q484.Local Q484.Readout Q484.Arch Q484.HeightGrid MvPolynomial
open scoped Classical

variable {I J F K V Λ Y : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [DecidableEq Λ]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut d e p r l u v n : ℕ} {A B W : ℝ}

set_option maxHeartbeats 1600000 in
theorem cm_mark_weighted_raw (σ : F →+* K) (S : Finset (Fin l → ℕ))
    (hS : ∀ i ∈ S, ∀ j, j ≤ i → j ∈ S)
    (idx : Y ≃ Λ × ↥S) (π : Equiv.Perm Λ)
    (q : MvPolynomial V F) (b : Λ → V → (Fin l → ℕ) → K)
    (hM : ∀ i x, CMMarkWeighted c φ R base N factor cut (fun t : ↥S => ∑ k, t.val k) d p A u v W
      (cmJetMatrix S (b i x)))
    (hq : ∀ m ∈ q.support, MatrixExpansion c φ R base N factor cut e r B
      (Matrix.of fun _ _ : Unit => σ (q.coeff m)))
    (hn : ∀ t ∈ S, (∑ k, t k) ≤ n) (hw : 1 ≤ W)
    (hR : ∀ i, 0 ≤ R i) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    MatrixExpansion c φ R base N factor cut (q.totalDegree*d+e+u*n) (q.totalDegree*p+r+v*n)
      (A^q.totalDegree*B*W^n)
      (shiftedJet S idx π (fun i => letterCoeff (MvPolynomial.map σ q) (b i))) := by
  refine cm_mark_shifted_jet S idx π _
    (fun i => cmJetMatrix S (letterCoeff (MvPolynomial.map σ q) (b i))) ?_ ?_
  · intro i t u
    rfl
  intro i
  rw [cmJetMatrix_letterCoeff S hS, support_map_of_injective q σ.injective]
  simp only [MvPolynomial.coeff_map]
  have hw₀ := zero_le_one.trans hw
  have e := cm_mark_weighted_polynomial q σ (fun x => cmJetMatrix S (b i x)) (hM i)
    (fun m hm => cm_mark_weighted_scalar (hq m hm) hB hw₀) hR hA hB hw₀
  exact e.full hw (fun t => hn t.val t.property)

end Q484.Signed
