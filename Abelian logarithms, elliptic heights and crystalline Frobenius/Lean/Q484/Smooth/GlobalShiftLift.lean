import Q484.Smooth.GlobalShiftJointField
import Q484.Smooth.GlobalShiftJointRank
import Q484.Smooth.GlobalShiftJointError
import Q484.Smooth.GlobalShiftRepeat

namespace Q484.Smooth
open Q484.Compression Q484.Corners
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {R G K : Type} [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
    [Field K] {d J s : ℕ} {B ε : ℝ}

theorem globalShift_lift (Λ A : Type) [Fintype Λ] [DecidableEq Λ] [Fintype A] [DecidableEq A]
    (τ : K →+* ℂ) (U : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (Z : R → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hz : ∀ r i j, ‖Z r i j‖ ≤ B)
    (h : ∀ r, ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (U r).map τ = Z r + L + E ∧ L.rank ≤ s ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    let X := Λ × ((A × (R → G)) × (R → JetIndex d J))
    ∃ L E : Matrix X X ℂ,
      (globalBlocks (fun _ : Λ => globalShiftJointField A U)).map τ =
        globalBlocks (fun _ : Λ => globalShiftJoint A Z) + L + E ∧
      L.rank ≤ Fintype.card Λ * (Fintype.card A * (Fintype.card R * s *
        Fintype.card (JetIndex d J × G) ^ (Fintype.card R - 1))) ∧
      ∀ i j, ‖E i j‖ ≤ (Fintype.card R : ℝ) * ε * (B + ε)^(Fintype.card R - 1) := by
  intro X
  choose L E hU hL hE using h
  refine globalShift_repeat Λ τ (globalShiftJointField A U) (globalShiftJoint A Z)
    (globalShiftJoint A (Z + E)) (by positivity) ?_ ?_
  · rw [globalShiftJointField_map]
    apply globalShiftJoint_rank
    intro r
    change ((U r).map τ - (Z r + E r)).rank ≤ s
    rw [hU, show Z r + L r + E r - (Z r + E r) = L r by abel]
    exact hL r
  · exact globalShiftJointError A Z E (add_nonneg hB hε) hε
      (fun r i j => (hz r i j).trans (le_add_of_nonneg_right hε))
      (fun r i j => (norm_add_le _ _).trans (add_le_add (hz r i j) (hE r i j))) hE

end Q484.Smooth
