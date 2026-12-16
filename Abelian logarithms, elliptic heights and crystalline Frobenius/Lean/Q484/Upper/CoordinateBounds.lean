import Q484.Compression.CoordinateCost
import Q484.Compression.CoordinateEntry

namespace Q484.Upper
open Q484.Compression
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem coordinateBounds {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : CoordinateInputs Ξ X D κ W k m J d₀ N full q)
    (B : ℕ) (P : ℝ) (V : ↥full → Fin n₀ → ℕ) {B₁ : ℝ} {fee : ℕ}
    (hP : 0 ≤ P) (hoff : ∀ ξ w j a, (u.offset ξ w j a).natAbs ≤ B)
    (hp : ∀ w a i, i ∈ fullᶜ → ‖u.proper w a i‖ ≤ P)
    (hs : ∀ w a, (u.scalar w a).re = 0)
    (hV : ∀ w a j i, (u.Δ w a j i).natAbs ≤ V j i)
    (hB₁ : (Fintype.card ((↥full → D) × (W × (Fin k → Fin N))) : ℝ) *
      (max 1 ((fullᶜ).card * ((Fintype.card κ : ℝ)^k * (((N - 1 + B : ℕ) : ℝ)^k * P)))) ^ J ≤ B₁)
    (hfee : coordinateFee D κ W k m J d₀ N full q (fun _ => B) V ≤ fee) :
    (∀ j a i l, ‖u.M j a i l‖ ≤ B₁) ∧ (∀ j, u.cost j ≤ fee) := by
  exact ⟨fun j a i l => (u.M_bound B P hP hoff hp hs j a i l).trans hB₁,
    fun j => (u.cost_le j (fun _ => B) V (hoff j) hV).trans hfee⟩

end Q484.Upper
