import Q484.Compression.GlobalCost
import Q484.Compression.FeeScale

noncomputable section
namespace Q484.Compression
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}

theorem GlobalInputs.cost_scale {Ξ X D κ W : Type} {k m J d₀ N : ℕ}
    {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : GlobalInputs Ξ X D κ W k m J d₀ N full q)
    (l : Ξ) (U : ℕ) (V : ↥full → Fin n₀ → ℕ)
    (hU : ∀ s i w a, (u.x l s i w a).natAbs ≤ U)
    (hV : ∀ w a j i, (u.Δ w a j i).natAbs ≤ V j i)
    (R : ℝ) (hR : 1 ≤ R) (hsize : 16 * (full.card : ℝ) * (1 + n₀) ≤ R^5)
    (hr : R^8 ≤ (tileRows d₀ (∏ i, q i) : ℝ))
    (hs : ∀ j i, R^8 * ((Fintype.card κ * (U * V j i) : ℕ) : ℝ)
      ≤ ((N * q i : ℕ) : ℝ)) :
    let Y' := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) ×
      ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D))) ×
      (↥full → Fin (tileRows d₀ (∏ i, q i))))
    Fintype.card Y' ≤ 2 * Fintype.card X →
      (u.cost l : ℝ) ≤ (Fintype.card X : ℝ) / R^3 := by
  intro Y' hd
  refine (Nat.cast_le.mpr (u.cost_le l U V hU hV)).trans ?_
  refine fee_scale (slots := full.card) (dirs := n₀)
    (rows := tileRows d₀ (∏ i, q i)) hR hsize hr hd ?_
  intro r L hl hr' hle
  apply globalFee_ratio D κ W k m J d₀ N full q U V r L hl hr'
  intro j i
  have hh := (mul_le_mul_of_nonneg_right hle
    (Nat.cast_nonneg (α := ℝ) (Fintype.card κ * (U * V j i)))).trans (hs j i)
  exact_mod_cast hh

end Q484.Compression

