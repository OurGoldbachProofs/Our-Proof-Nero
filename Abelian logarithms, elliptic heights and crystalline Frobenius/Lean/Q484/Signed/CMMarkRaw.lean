import Q484.Signed.CMMarkCoeffMap
import Q484.Signed.CMMarkPolynomialExpand
import Q484.Signed.CMMarkShiftedJet

namespace Q484.Signed
open Q484.Local Q484.Readout Q484.Arch Q484.HeightGrid MvPolynomial
open scoped Classical

variable {I J F K V Λ Y : Type} [Field F] [NumberField F]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [DecidableEq Λ]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut d e p r l : ℕ} {A B : ℝ}

set_option maxHeartbeats 1600000 in
theorem cm_mark_raw (σ : F →+* K) (S : Finset (Fin l → ℕ))
    (hS : ∀ i ∈ S, ∀ j, j ≤ i → j ∈ S)
    (idx : Y ≃ Λ × ↥S) (π : Equiv.Perm Λ)
    (q : MvPolynomial V F) (a : Λ → V → (Fin l → ℕ) → F)
    (U : Matrix Y Y F) (hu : U = shiftedJet S idx π (fun i => letterCoeff q (a i)))
    (hM : ∀ i v, MatrixExpansion c φ R base N factor cut d p A
      (cmJetMatrix S (fun t => σ (a i v t))))
    (hq : ∀ m ∈ q.support, MatrixExpansion c φ R base N factor cut e r B
      (σ (q.coeff m) • (1 : Matrix ↥S ↥S K)))
    (hR : ∀ i, 0 ≤ R i) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    MatrixExpansion c φ R base N factor cut (q.totalDegree*d+e) (q.totalDegree*p+r)
      (A^q.totalDegree*B) (U.map σ) := by
  rw [mark_letterJet_map σ S idx π q a U hu]
  let b := fun i v t => σ (a i v t)
  refine cm_mark_shifted_jet S idx π _
    (fun i => cmJetMatrix S (letterCoeff (MvPolynomial.map σ q) (b i))) ?_ ?_
  · intro i t u
    rfl
  intro i
  rw [cmJetMatrix_letterCoeff S hS, support_map_of_injective q σ.injective]
  simp only [MvPolynomial.coeff_map]
  exact cm_mark_polynomial_expand q σ (fun v => cmJetMatrix S (b i v)) (hM i) hq hR hA hB

end Q484.Signed
