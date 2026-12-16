import Q484.Compression.AssembleGlobal
import Q484.Tensor.TileFine

noncomputable section
namespace Q484.Compression
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}

theorem GlobalInputs.expanded_size {Ξ X D κ W : Type} {k m J d₀ N : ℕ}
    {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : GlobalInputs Ξ X D κ W k m J d₀ N full q)
    (A : ℕ) (ha : 2 ≤ A) (hd : 0 < d₀)
    (h : (∏ i, q i)*full.card*2*A^1000 ≤ d₀) :
    let Y' := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) ×
      ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D))) ×
      (↥full → Fin (tileRows d₀ (∏ i, q i))))
    Fintype.card Y' ≤ 2 * Fintype.card X := by
  intro Y'
  letI := u.finΛ
  letI := u.decΛ
  letI := u.finH
  let X₀ := ((RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)
  have hX : Fintype.card X₀ ≤ Fintype.card X := by
    have hmul := Matrix.rank_mul_le_left u.R u.C
    rw [u.hrc, Matrix.rank_one] at hmul
    exact hmul.trans u.R.rank_le_card_width
  have hc := (coordinate_card_compare (W := W) full u.H m J k d₀ u.e q u.hq u.hm).2
  have hy : d₀ ^ full.card * Fintype.card Y' ≤
      (d₀ + (∏ i, q i) - 1)^full.card * Fintype.card X₀ := by
    refine le_trans (le_of_eq ?_) hc
    unfold Y'
    simp only [Fintype.card_prod]
    ac_rfl
  have hu : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
  have hb : 1 + 1/(A : ℝ)^1000 ≤ 2 := by
    have hh := div_le_self (show (0:ℝ) ≤ 1 by norm_num) (one_le_pow₀ hu (n := 1000))
    linarith
  have hy' := (tileFineCancel h ha hd hy).trans (mul_le_mul_of_nonneg_right hb
    (Nat.cast_nonneg (α := ℝ) (Fintype.card X₀)))
  exact (show Fintype.card Y' ≤ 2 * Fintype.card X₀ by exact_mod_cast hy').trans
    (Nat.mul_le_mul_left 2 hX)

end Q484.Compression
