import Q484.Upper.ShiftChart
import Q484.Upper.CouplingChart
import Q484.Upper.RightNorm
import Q484.Smooth.WordLocal

namespace Q484.Upper
open Q484.Smooth Q484.Compression
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {σ Λ W X K T : Type} [Field K] [CharZero K]
  [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ] [Fintype W] [DecidableEq W]
  [Fintype X] [DecidableEq X] {k N : ℕ} [NeZero N]

theorem selectedLetters (τ : K →+* ℂ) (full : Finset σ) (m L : ℕ)
    (C : T → Matrix X (CouplingColumns full m L Λ W k N) ℂ)
    (D : T → Matrix (CouplingColumns full m L Λ W k N) X ℂ)
    (hcd : ∀ t, C t * D t = 1)
    (Z₁ : T → (Fin k → ℤ) → Matrix X X K) (Z₂ : T → Finset (Fin k) → Matrix X X K)
    (q : T → ↥(Finset.univ : Finset (Finset (Fin k))) →
      W → (↥full → Λ) → ℂ × (σ → ℂ))
    (P : T → (Fin k → ℤ) ⊕ Finset (Fin k) → Matrix X X ℂ)
    (hP : ∀ t l, P t l = C t * selectionAlphabet N Finset.univ (q t)
      (spectatorAction W (labelAction full m L)) l * D t)
    {r : ℕ} {B ε : ℝ} (hb : ∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B)
    (left : ∀ t (v : Fin k → ℤ), (∀ j, (v j).natAbs ≤ m) →
      Nonempty (ShiftChart τ (Z₁ t v) (C t) v r ε))
    (right : ∀ t s, Nonempty (CouplingChart τ (Z₂ t s) full m L (C t) (D t) Finset.univ
      (q t) s r ε)) :
    let encode := fun (t : T) (l : (Fin k → ℤ) ⊕ Finset (Fin k)) => (t,l)
    let Z := fun tl : T × ((Fin k → ℤ) ⊕ Finset (Fin k)) => Sum.elim (Z₁ tl.1) (Z₂ tl.1) tl.2
    ∀ t l, boundedLetter m l →
      ∃ E F : Matrix X X ℂ, (Z (encode t l)).map τ = P t l + E + F ∧
        E.rank ≤ r ∧ (∀ i j, ‖P t l i j‖ ≤ B) ∧ ∀ i j, ‖F i j‖ ≤ ε := by
  intro encode Z t l hl
  have bound := hb t l hl
  rw [hP] at bound ⊢
  cases l with
  | inl v =>
    obtain ⟨h⟩ := left t v hl
    obtain ⟨E,F,he,hr,hε⟩ := h.approx (D t) (hcd t) bound
    exact ⟨E,F,he,hr,bound,hε⟩
  | inr s =>
    obtain ⟨h⟩ := right t s
    obtain ⟨E,F,he,hr,hε⟩ := h.approx (hcd t)
    exact ⟨E,F,he,hr,bound,hε⟩

end Q484.Upper

