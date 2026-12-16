import Q484.Compression.WeightedScale
import Q484.Compression.WeightedGrowth

namespace Q484.Upper
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout Q484.Scales
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem weightedBounds {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : WeightedInputs Ξ X D κ W k m J d₀ N full q)
    (B : ℕ) (P : ℝ) (V : ↥full → Fin n₀ → ℕ) {B₁ : ℝ} {fee : ℕ}
    (hP : 0 ≤ P) (hoff : ∀ ξ l i w a, (u.x ξ l i w a).natAbs ≤ B ^ k)
    (hp : ∀ w a i, i ∈ fullᶜ → ‖u.proper w a i‖ ≤ P)
    (hs : ∀ w a, (u.scalar w a).re = 0)
    (hV : ∀ w a j i, (u.Δ w a j i).natAbs ≤ V j i)
    (hB₁ : (Fintype.card ((↥full → D) × (W × (Fin k → Fin N))) : ℝ) *
      (max 1 ((fullᶜ).card * ((Fintype.card κ : ℝ)^k * (((B : ℕ) : ℝ)^k * P)))) ^ J ≤ B₁)
    (hfee : weightedFee D κ W k m J d₀ N full q (fun _ => B) V ≤ fee) :
    (∀ j a i l, ‖u.M j a i l‖ ≤ B₁) ∧ (∀ j, u.cost j ≤ fee) := by
  exact ⟨fun j a i l => (u.M_bound B P hP hoff hp hs j a i l).trans hB₁,
    fun j => (u.cost_le j (fun _ => B) V (by simpa using hoff j) hV).trans hfee⟩

theorem weightedScaledBounds {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : WeightedInputs Ξ X D κ W k m J d₀ N full q)
 (c : ℝ) (hc : 0 ≤ c) (hm : 0 < m) (hR : 8 ≤ smoothR m) (B : ℕ) (P : ℝ) (hP : 0 ≤ P)
    (hoff : ∀ ξ l i w a, (u.x ξ l i w a).natAbs ≤ B ^ k)
    (hp : ∀ w a i, i ∈ fullᶜ → ‖u.proper w a i‖ ≤ P)
    (hs : ∀ w a, (u.scalar w a).re = 0)
    (hD : (Fintype.card D : ℝ) ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hW : (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * smoothR m ^ c))
    (hκ : (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hB : ((B : ℕ) : ℝ) ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hN : (N : ℝ) ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hP' : P ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hf : (full.card : ℝ) ≤ (m : ℝ) * smoothR m ^ c)
    (hg : ((fullᶜ).card : ℝ) ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hk : (k : ℝ) ≤ smoothR m ^ c)
    (hJ : (J : ℝ) ≤ (m : ℝ) * smoothR m ^ c)
    (V : ↥full → Fin n₀ → ℕ) (hV : ∀ w a j i, (u.Δ w a j i).natAbs ≤ V j i)
    (R : ℝ) (hR' : 1 ≤ R) (hsize : 16 * (full.card : ℝ) * (1 + n₀) ≤ R^5)
    (hr : R^8 ≤ (tileRows d₀ (∏ i, q i) : ℝ))
    (hstep : ∀ j i, R^8 * ((Fintype.card (Fin k → κ) * (B^k * V j i) : ℕ) : ℝ)
      ≤ ((N * q i : ℕ) : ℝ)) :
    let Y' := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) ×
      ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D))) ×
      (↥full → Fin (tileRows d₀ (∏ i, q i))))
    Fintype.card Y' ≤ 2 * Fintype.card X →
      (∀ j a i l, ‖u.M j a i l‖ ≤ (2 : ℝ) ^ ((m : ℝ) * smoothR m ^ (3*c+1))) ∧
      (∀ j, u.cost j ≤ ⌊(Fintype.card X : ℝ) / R^3⌋₊) := by
  intro Y' hd
  refine ⟨u.M_growth c hc hm hR B P hP hoff hp hs hD hW hκ hB hN hP' hf hg hk hJ, ?_⟩
  intro j
  apply Nat.le_floor
  exact u.cost_scale j (fun _ => B) V (by simpa using hoff j) hV R hR' hsize hr
    (by simpa using hstep) hd

end Q484.Upper
