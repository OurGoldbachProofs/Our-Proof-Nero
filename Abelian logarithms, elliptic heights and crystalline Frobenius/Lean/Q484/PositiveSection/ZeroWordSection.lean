import Q484.PositiveSection.ZeroWordCore
import Q484.PositiveSection.ZeroWordEval
import Q484.PositiveSection.ZeroJetDerivative
import Q484.PositiveSection.ZeroDeriv

namespace Q484.PositiveSection
open Q484.Local Q484.Readout MvPolynomial
open scoped Classical
variable {I F U : Type} [Field F] [NumberField F] [Fintype I] {l : ℕ}
set_option maxHeartbeats 3200000

theorem zeroWordSection (W : Fin l → I → MvPolynomial I F) (q : U → MvPolynomial I F)
    (K d e : ℕ) (H G : ℝ) (hd : ∀ u, (q u).totalDegree ≤ d)
    (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hP : jointEnvelope (K := F) (fun z => ∃ u j, (q u).coeff j = z) H)
    (hW : jointEnvelope (K := F) (fun z => ∃ i j a, (W i j).coeff a = z) G) :
    ∃ P : U → ↥(discIndices l K) → MvPolynomial I F,
      (∀ u k, (P u k).totalDegree ≤ d + K*e) ∧
      jointEnvelope (K := F) (fun z => ∃ u k j, (P u k).coeff j = z)
        (H + Real.log (((d:ℝ)+1)^Fintype.card I) +
          K * (G + Real.log ((((Fintype.card I:ℝ)+1)*((e:ℝ)+1)^Fintype.card I) *
            (((d+K*e:ℕ):ℝ)+1))) + Real.log (K.factorial : ℝ) + Real.log (((l:ℝ)+1)^K)) ∧
      ∀ u k (x : I → F) (a : I → (Fin l → ℕ) → F),
        (∀ i, algebraicJet (fun t => zeroWordD W t) (aeval x) (X i) = a i) →
        eval x (P u k) = letterCoeff (q u) a k.val := by
  obtain ⟨P,hdP,hcost,hval⟩ := zeroWordCore W q K d e H G hd he hP hW
  refine ⟨P,hdP,hcost,?_⟩
  intro u k x a ha
  have h := zeroWordJet (zeroWordD W) (aeval x) X (q u)
  rw [aeval_X_left, AlgHom.id_apply, funext ha] at h
  rw [hval, h]

#print axioms zeroWordSection
end Q484.PositiveSection
