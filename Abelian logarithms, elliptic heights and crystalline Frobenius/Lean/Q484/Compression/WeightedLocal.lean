import Q484.Compression.WeightedScale
import Q484.Compression.WeightedWidth

noncomputable section
namespace Q484.Compression
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}

theorem WeightedInputs.cost_local {Ξ X D κ W : Type} {k m J d₀ N : ℕ}
    {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : WeightedInputs Ξ X D κ W k m J d₀ N full q)
    (l : Ξ) (U : Fin k → ℕ) (V : ↥full → Fin n₀ → ℕ)
    (hU : ∀ s i w a, (u.x l s i w a).natAbs ≤ ∏ t, U t)
    (hV : ∀ w a j i, (u.Δ w a j i).natAbs ≤ V j i)
    (R : ℝ) (hR : 1 ≤ R) (P A : ℕ) (hN : N = P^k)
    (hwidth : ∀ t, (U t : ℝ) ≤ P * R^40)
    (hsize : 16 * (A : ℝ)^501 ≤ R) (hf : full.card ≤ A) (hd : 1 + n₀ ≤ A^500)
    (hr : R^8 ≤ (tileRows d₀ (∏ i, q i) : ℝ))
    (hs : ∀ j i, R^(8+40*k) * Fintype.card (Fin k → κ) * V j i ≤ (q i : ℝ)) :
    let Y' := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) ×
      ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D))) ×
      (↥full → Fin (tileRows d₀ (∏ i, q i))))
    Fintype.card Y' ≤ 2 * Fintype.card X →
      u.cost l ≤ ⌊(Fintype.card X : ℝ) / R^3⌋₊ := by
  intro Y' hdim
  apply Nat.le_floor
  exact u.cost_scale l U V hU hV R hR (weightedSlots hR hsize hf hd) hr
    (fun j i => weightedWidth U _ _ _ R hR hN hwidth (hs j i)) hdim

end Q484.Compression
