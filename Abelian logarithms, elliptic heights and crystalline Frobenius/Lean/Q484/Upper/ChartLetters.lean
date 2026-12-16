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

abbrev LetterSpace (T : Type) (k : ℕ) := (Fin k → ℤ) ⊕ (T × Finset (Fin k))
def encodeLetter (t : T) : (Fin k → ℤ) ⊕ Finset (Fin k) → LetterSpace T k :=
  Sum.map id (fun l => (t,l))

theorem chartLetters (τ : K →+* ℂ) (full : Finset σ) (m L : ℕ)
    (C : Matrix X (CouplingColumns full m L Λ W k N) ℂ)
    (D : Matrix (CouplingColumns full m L Λ W k N) X ℂ)
    (hcd : C * D = 1)
    (Z₁ : (Fin k → ℤ) → Matrix X X K) (Z₂ : T → Finset (Fin k) → Matrix X X K)
    (q : LetterSpace T k → ↥(Finset.univ : Finset (Finset (Fin k))) →
      W → (↥full → Λ) → ℂ × (σ → ℂ))
    (P : T → (Fin k → ℤ) ⊕ Finset (Fin k) → Matrix X X ℂ)
    (hP : ∀ t l, P t l = C * selectionAlphabet N Finset.univ (q (encodeLetter t l))
      (spectatorAction W (labelAction full m L)) l * D)
    {r : ℕ} {B ε : ℝ} (hb : ∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B)
    (left : ∀ v : Fin k → ℤ, (∀ j, (v j).natAbs ≤ m) →
      Nonempty (ShiftChart τ (Z₁ v) C v r ε))
    (right : ∀ t s, Nonempty (CouplingChart τ (Z₂ t s) full m L C D Finset.univ
      (q (.inr (t,s))) s r ε)) :
    let Z := Sum.elim Z₁ (fun tl : T × Finset (Fin k) => Z₂ tl.1 tl.2)
    ∀ t l, boundedLetter m l →
      ∃ E F : Matrix X X ℂ, (Z (encodeLetter t l)).map τ = P t l + E + F ∧
        E.rank ≤ r ∧ (∀ i j, ‖P t l i j‖ ≤ B) ∧ ∀ i j, ‖F i j‖ ≤ ε := by
  intro Z t l hl
  have bound := hb t l hl
  rw [hP] at bound ⊢
  cases l with
  | inl v =>
    obtain ⟨h⟩ := left v hl
    obtain ⟨E,F,he,hr,hε⟩ := h.approx D hcd bound
    exact ⟨E,F,he,hr,bound,hε⟩
  | inr s =>
    obtain ⟨h⟩ := right t s
    obtain ⟨E,F,he,hr,hε⟩ := h.approx hcd
    exact ⟨E,F,he,hr,bound,hε⟩

end Q484.Upper
