import Q484.Corners.CosetPhaseBound
import Q484.Corners.CosetShiftBound
import Q484.Corners.Reorder
namespace Q484.Corners
open Q484.Smooth Q484.Compression Q484.Readout Q484.Tensor MvPolynomial
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W Λ₀ W₀ : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]
    [∀ i, NeZero (N * q i)] (u : CosetInputs Ξ X D κ W k m J d₀ N full q)

theorem cosetEntryBound (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))
    (l : Ξ) 
    (P U : ℝ) (hU : 0 ≤ U)
    (hx : ∀ s i w a, ‖(u.x l s i w a : ℂ)‖ ≤ U)
    (hc : ∀ w a p, (u.scalar w a p).re = 0)
    (hz : ∀ w a j, ‖gridLabelB full u.B₀ j (u.Δ w a j)‖ ≤ P)
    (hp : ∀ w a j, j ∈ fullᶜ → ‖u.proper w a j‖ ≤ P) :
    let K := J + full.card * (m-1)
    let L := max 1 ((Fintype.card κ : ℝ) * (U * P))
    ∀ x y, ‖u.U₀ l x y‖ ≤
      (Fintype.card (RetainedBox full m J × (Λ₀ × W₀ × (Fin k → Fin N))) : ℝ)^2 *
        u.a₁ * u.b₁ * (max 1 ((Fintype.card σ : ℝ) * L))^K := by
  letI := u.finΛ
  letI := u.decΛ
  intro K L x y
  cases hl : u.letter l with
  | inr s => exact cosetPhaseBound u b l s hl P U hU (hx s) hc hz hp x y
  | inl f =>
    have h := cosetShift_bound u l f hl x y
    have hcard := Fintype.card_congr (reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b)
    rw [hcard]
    exact h.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h)
      (one_le_pow₀ (le_max_left _ _)))

end Q484.Corners
