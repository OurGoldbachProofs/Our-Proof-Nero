import Q484.AddChange.Linear
import Q484.AddChange.LayerEnvelope
import Q484.Local.WaveJet

namespace Q484.AddChange
open Q484.Local Q484.Mixed Q484.Tensor MvPolynomial

/-- A row can use different finite combinations at each frequency, multi-index
and parameter monomial. Only the number of summands enters the cost. -/
theorem waveLayer {L I V X T : Type} [Field L] [NumberField L] {n d m₀ s₀ : ℕ}
    (y : ℝ) (J N A R : ℕ) (hN : 0 < N)
    (B : I → X → (Fin n → ℕ) → L)
    (jet : (Fin (m₀*s₀) × Bool) → ℤ → I → (Fin d → ℕ) → MvPolynomial V L)
    {H G : ℝ} {weights : L → Prop} (hw : jointEnvelope weights G)
    (hb : ∀ i, jointEnvelope (K := L)
      (fun z => ∃ x, ∃ k : Fin n → ℕ, (∑ j, k j) ≤ A ∧ B i x k = z) H)
    (he : ∀ i (u : waveDomain m₀ s₀ y) (k : Fin d → ℕ), (∑ j, k j) ≤ J → ∀ e,
      ∃ (s : Finset T) (f g : T → L), s.card ≤ R ∧
        (∀ t ∈ s, ∃ x, ∃ j h : ℕ, j ≤ N ∧ h ≤ A ∧
          ∃ a, (layerPolynomial (B i x) ((j : L) / N) h).coeff a = f t) ∧
        (∀ t ∈ s, weights (g t)) ∧
        (∑ t ∈ s, f t * g t) = (jet u.1.1 u.1.2 i k).coeff e) :
    ∀ i, jointEnvelope (K := L) (fun z => ∃ u : waveDomain m₀ s₀ y,
      ∃ k : Fin d → ℕ, (∑ j, k j) ≤ J ∧ ∃ e, (jet u.1.1 u.1.2 i k).coeff e = z)
      (H + A * Real.log N + G + Real.log ((R : ℝ) + 1)) := by
  intro i
  have h := layerEnvelope (B i) A N hN (hb i)
  refine (jointEnvelope_linear (X := T) h hw R).mono ?_ le_rfl
  rintro _ ⟨u,k,hk,e,rfl⟩
  exact he i u k hk e

end Q484.AddChange
