import Q484.AddChange.LayerCoeff
import Q484.AddChange.RatioEnvelope
import Q484.AddChange.Multiply
import Q484.AddChange.LetterSum

namespace Q484.AddChange
open Q484.Local Q484.Mixed

theorem layerEnvelope {L X : Type} [Field L] [NumberField L] {d : ℕ}
    (B : X → (Fin d → ℕ) → L) (J N : ℕ) (hN : 0 < N) {H : ℝ}
    (h : jointEnvelope (K := L) (fun z => ∃ x, ∃ k : Fin d → ℕ, (∑ i, k i) ≤ J ∧ B x k = z) H) :
    jointEnvelope (K := L) (fun z => ∃ x, ∃ j h : ℕ, j ≤ N ∧ h ≤ J ∧
      ∃ e, (layerPolynomial (B x) ((j : L) / N) h).coeff e = z) (H + J * Real.log N) := by
  refine (jointEnvelope_multiply h (ratioEnvelope N hN) J).mono ?_ le_rfl
  rintro _ ⟨x,j,t,hj,ht,e,rfl⟩
  rcases layerCoeff (B x) ((j : L) / N) t e with hz | ⟨k,hk,he⟩
  · exact Or.inl hz
  · exact Or.inr ⟨_,_,t,⟨x,k,hk.le.trans ht,rfl⟩,⟨j,hj,rfl⟩,ht,he.symm⟩

end Q484.AddChange
