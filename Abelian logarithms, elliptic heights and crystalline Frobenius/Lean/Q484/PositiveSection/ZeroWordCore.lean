import Q484.PositiveSection.ZeroWordSum
import Q484.PositiveSection.ZeroWordRing
import Q484.PositiveSection.ZeroJetDerivative
import Q484.PositiveSection.ZeroDeriv

namespace Q484.PositiveSection
open Q484.Local Q484.Readout MvPolynomial
open scoped Classical
variable {I F U : Type} [Field F] [NumberField F] [Fintype I] {l : ℕ}
set_option maxHeartbeats 3200000

theorem zeroWordCore (W : Fin l → I → MvPolynomial I F) (q : U → MvPolynomial I F)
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
      ∀ u k (x : I → F), eval x (P u k) =
        algebraicJet (fun i => zeroWordD W i) (aeval x) (q u) k.val := by
  let V := fun (n : ℕ) (a : Fin n → Fin l) (u : U) =>
    wordDeriv (fun i p => ∑ j, W i j * pderiv j p) a (q u)
  obtain ⟨hdeg,hcost⟩ := zeroJetDerivative W q K d e H G hd he hP hW
  refine ⟨fun u k => zeroWordSum V u k.val, zeroWordSum_degree V K _ hdeg,
    zeroWordSum_envelope V K _ hcost, ?_⟩
  intro u k x
  rw [zeroWordSum_eval, algebraicJet]
  unfold V
  simp only [aeval_eq_eval, zeroWordD_word]

#print axioms zeroWordCore
end Q484.PositiveSection
