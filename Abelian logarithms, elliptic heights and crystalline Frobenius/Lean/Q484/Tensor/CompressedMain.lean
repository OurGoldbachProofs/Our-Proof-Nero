import Q484.Upper.SelectedChain

namespace Q484.Tensor
open Q484.Compression Q484.Upper

variable {L S A H : Type} [Fintype H] [DecidableEq H] [DecidableEq A]

theorem compressedMain (I : Type) [DecidableEq I]
    (M : L → A → Matrix H H ℂ) (terms : S → List (ℂ × List L))
    {B T : ℝ} (hB : 1 ≤ B) (hM : ∀ l b x y, ‖M l b x y‖ ≤ B)
    (hterms : ∀ a, stationCost (Fintype.card H) B (terms a) * B ≤ T) :
    (∀ a b x y, ‖station (fun l => M l b) (terms a) x y‖ ≤ T) ∧
    (∀ a x y, ‖repeatedBlock I (Matrix.blockDiagonal
      (fun b => station (fun l => M l b) (terms a))) x y‖ ≤ T) := by
  have hs (a : S) (b : A) (x y : H) :
      ‖station (fun l => M l b) (terms a) x y‖ ≤ T :=
    (selected_station_norm (fun l => M l b) B hB (fun l => hM l b)
      (terms a) x y).trans (hterms a)
  refine ⟨hs, ?_⟩
  intro a x y
  have hT := (norm_nonneg _).trans (hs a x.1.2 x.1.1 y.1.1)
  simp only [repeatedBlock, Matrix.blockDiagonal_apply]
  split
  · split
    · exact hs _ _ _ _
    · simpa using hT
  · simpa using hT

theorem compressedMain_budget (I : Type) [DecidableEq I]
    (M : L → A → Matrix H H ℂ) (terms : S → List (ℂ × List L))
    {B P T : ℝ} (hB : 1 ≤ B) (hM : ∀ l b x y, ‖M l b x y‖ ≤ B)
    (hterms : ∀ a, stationCost (Fintype.card H) B (terms a) ≤ P) (hT : P * B ≤ T) :
    (∀ a b x y, ‖station (fun l => M l b) (terms a) x y‖ ≤ T) ∧
    (∀ a x y, ‖repeatedBlock I (Matrix.blockDiagonal
      (fun b => station (fun l => M l b) (terms a))) x y‖ ≤ T) :=
  compressedMain I M terms hB hM (fun a =>
    (mul_le_mul_of_nonneg_right (hterms a) (zero_le_one.trans hB)).trans hT)

end Q484.Tensor
