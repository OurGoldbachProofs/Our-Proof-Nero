import Q484.PositiveSection.LetterMask
import Q484.Local.LiftEnvelope

namespace Q484.PositiveSection
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper
open scoped NumberField Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

variable {α β σ K G Ξ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ)
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (w : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)

open Q484.Local

theorem zeroWordMask
    (hs : ∀ l, s l = 1 ∨ s l = -1)
    (hden : ∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1)
    (hχ : ∀ r, Function.Injective (χ r)) (hζ : ζ ^ N = 1) :
    let T := J + full.card * (m-1)
    let den := Fintype.card (α × β → G) * T.factorial
    let B := (1 + Fintype.card ↥(allSelections α (β × Fin d)) * (Fintype.card σ : ℝ) *
      (1 + J₀ : ℝ)^Fintype.card (α × β)) ^ T
    jointEnvelope (K := K) (fun z => ∃ l mask, letter l = Sum.inr mask ∧
      ∃ i j, letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l i j = z)
      (Real.log den + Real.log (max 1 B)) := by
  intro T den B
  have hd : den ≠ 0 := Nat.mul_ne_zero Fintype.card_pos.ne' (Nat.factorial_ne_zero _)
  apply principal_joint_envelope _ den hd B
  · rintro _ ⟨l, mask, he, i, j, rfl⟩
    exact (letterMask P₀ full m J J₀ letter s Z₀ w χ ζ Q l mask he
      (hs l) hden hall hχ hζ).1 i j
  · rintro _ ⟨l, mask, he, i, j, rfl⟩ ψ
    exact (letterMask P₀ full m J J₀ letter s Z₀ w χ ζ Q l mask he
      (hs l) hden hall hχ hζ).2 ψ i j

end Q484.PositiveSection
