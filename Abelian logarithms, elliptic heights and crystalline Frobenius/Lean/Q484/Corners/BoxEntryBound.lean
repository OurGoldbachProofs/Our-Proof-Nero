import Q484.Corners.BoxPhaseBound
import Q484.Corners.BoxShiftBound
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
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

theorem boxEntryBound (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))
    (l : Ξ) 
    (P U M : ℝ) (hU : 0 ≤ U) (hM : 0 ≤ M)
    (hx : ∀ s i w a, ‖(u.x l s i w a : ℂ)‖ ≤ U)
    (hc : ∀ w a p, (u.scalar w a p).re = 0)
    (hz : ∀ w a j, ‖gridLabelB full u.B₀ j (u.Δ w a j)‖ ≤ P)
    (hp : ∀ w a j, j ∈ fullᶜ → ‖u.proper w a j‖ ≤ P)
    (hf : ∀ f, u.letter l = .inl f → ∀ i j, ‖f i j‖ ≤ M) :
    let K := J + full.card * (m-1)
    let L := max 1 ((Fintype.card κ : ℝ) * (U * P))
    ∀ x y, ‖u.U₀ l x y‖ ≤
      (Fintype.card (RetainedBox full m J × (Λ₀ × W₀ × (Fin k → Fin N))) : ℝ)^2 *
        u.a₁ * u.b₁ * max M ((max 1 ((Fintype.card σ : ℝ) * L))^K) := by
  letI := u.finΛ
  letI := u.decΛ
  intro K L x y
  have hcard := Fintype.card_congr (reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b)
  have hn : 0 ≤ (Fintype.card (RetainedBox full m J × (Λ₀ × W₀ × (Fin k → Fin N))) : ℝ)^2 *
        u.a₁ * u.b₁ := by
    rw [hcard]
    let T := ((RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)
    change 0 ≤ (Fintype.card T : ℝ)^2 * u.a₁ * u.b₁
    cases isEmpty_or_nonempty T with
    | inl he =>
      letI := he
      simp
    | inr he =>
      obtain ⟨t⟩ := he
      exact mul_nonneg (mul_nonneg (sq_nonneg _) ((norm_nonneg _).trans (u.hc₁ x t)))
        ((norm_nonneg _).trans (u.hr₁ t y))
  cases hl : u.letter l with
  | inr s =>
    exact (boxPhaseBound u b l s hl P U hU (hx s) hc hz hp x y).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hn)
  | inl f =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) hn)
    rw [hcard]
    exact boxShift_bound u l f hl M hM (hf f hl) x y

end Q484.Corners
