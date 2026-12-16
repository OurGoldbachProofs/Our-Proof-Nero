import Q484.Compression.PhaseSub
import Q484.Compression.ExpandMatrix

noncomputable section
namespace Q484.Compression
set_option synthInstance.maxSize 512
open MvPolynomial

variable {ι U : Type*} [DecidableEq ι] [Fintype U] [DecidableEq U]

theorem phase_conjugation (S : Finset (Finset ι))
    (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S)
    (full : Finset ↥S) (H : Matrix ↥full U ℂ)
    (fixing : ∀ r : ι → ℂ, ∀ i ∈ full, ∀ j,
      cornerDownMatrix S r i j = if i = j then 1 else 0)
    (ρ Δ : ι → ℂ) (m J n : ℕ) (w : ℕ → ℂ)
    (hd : 0 < ((collapsedFull ↥(fullᶜ) U)ᶜ).card) :
    let F := collapsedFull ↥(fullᶜ) U
    let C := retainedMatrix F m J (subEnd (collapsedSub full H (cornerDownMatrix S ρ)))
    let D := retainedMatrix F m J (subEnd (collapsedSub full H (cornerDownMatrix S (-ρ))))
    let M := fun r => retainedMatrix F m J (polyMul
      (phaseCoupling n w (phase S (rowForm (expandMatrix full H)) r)))
    C * D = 1 ∧ D * C = 1 ∧ J * (M (ρ+Δ) - C * M Δ * D).rank ≤
      (Fᶜ).card * (Fintype.card U * (m-1)) * Fintype.card (RetainedBox F m J) := by
  intro F C D M
  have hsub := phaseCoupling_substitution S (expandMatrix full H)
    (collapsedSub full H (cornerDownMatrix S ρ)) ρ Δ hS
    (expandMatrix_intertwine full H _ (fixing ρ)) n w
  obtain ⟨h₁,h₂,h₃⟩ := collapsed_conjugation full H
    (cornerDownMatrix S ρ) (cornerDownMatrix S (-ρ)) (fixing ρ) (fixing (-ρ))
    (cornerDown_neg_mul S ρ hS) (cornerDown_mul_neg S ρ hS) m J
    (phaseCoupling n w (phase S (rowForm (expandMatrix full H)) Δ)) hd
  rw [hsub] at h₃
  exact ⟨h₁,h₂,h₃⟩

end Q484.Compression

