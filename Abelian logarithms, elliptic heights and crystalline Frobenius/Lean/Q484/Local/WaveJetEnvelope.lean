import Q484.Local.WaveJet
import Q484.Local.JetEnvelope

namespace Q484.Local
open NumberField MvPolynomial Q484.Tensor

theorem waveJetEnvelope {F I V A R : Type} [Field F] [NumberField F] [Fintype A]
    {d m₀ s₀ : ℕ} (y : ℝ) (J : ℕ)
    (jet : (Fin (m₀*s₀) × Bool) → ℤ → I → (Fin d → ℕ) → MvPolynomial V F)
    (P : R → MvPolynomial A F) (x : I → A → F) (D : ℕ) (Hcoeff Hpoint : ℝ)
    (hd : ∀ j, (P j).totalDegree ≤ D)
    (hc : jointEnvelope (K := F) (fun z => ∃ j a, (P j).coeff a = z) Hcoeff)
    (hx : ∀ i, jointEnvelope (K := F) (fun z => ∃ r, x i r = z) Hpoint)
    (he : ∀ i (u : waveDomain m₀ s₀ y) (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      ∀ e, ∃ j, eval (x i) (P j) = (jet u.1.1 u.1.2 i k).coeff e) :
    ∀ i, jointEnvelope (K := F) (fun z => ∃ u : waveDomain m₀ s₀ y,
      ∃ k : Fin d → ℕ, (∑ j, k j) ≤ J ∧ ∃ e, (jet u.1.1 u.1.2 i k).coeff e = z)
      (Hcoeff + Hpoint * D + Real.log (((D : ℝ) + 1) ^ Fintype.card A)) := by
  intro i
  refine jetEnvelope P (x i) _ D Hcoeff Hpoint hd hc (hx i) ?_
  rintro _ ⟨u,k,hk,e,rfl⟩
  exact he i u k hk e

end Q484.Local
