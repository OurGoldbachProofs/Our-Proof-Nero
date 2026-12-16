import Q484.PositiveSection.LetterTensorWords
import Q484.PositiveSection.LetterTensorRankBudget
import Q484.Smooth.GlobalShiftLift

namespace Q484.PositiveSection
open Q484.Smooth Q484.Compression
open scoped Classical

set_option maxHeartbeats 2600000 in
theorem letterTensorError (Λ T : Type) [Fintype Λ] [DecidableEq Λ]
    [Fintype T] [DecidableEq T] {R G K : Type} [Fintype R] [DecidableEq R]
    [Fintype G] [DecidableEq G] [Field K] {d J s : ℕ}
    (τ : K →+* ℂ) (U : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (Z : R → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    {B ε δ r : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (hr : 1 ≤ r)
    (ht : Fintype.card R ≤ ⌈r⌉₊^2) (hd : 1 ≤ Fintype.card (JetIndex d J × G))
    (hs : (s:ℝ)*r^31 ≤ Fintype.card (JetIndex d J × G)*(2:ℝ))
    (hδ : (Fintype.card R:ℝ)*ε*(B+ε)^(Fintype.card R-1) ≤ δ)
    (hz : ∀ b i j, ‖Z b i j‖ ≤ B)
    (h : ∀ b, ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (U b).map τ = Z b + L + E ∧ L.rank ≤ s ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    let X := Λ × ((T × (R → G)) × (R → JetIndex d J))
    let loss := Fintype.card Λ * (Fintype.card T * (Fintype.card R * s *
      Fintype.card (JetIndex d J × G) ^ (Fintype.card R - 1)))
    (loss:ℝ)*r^29 ≤ Fintype.card X * (8:ℝ) ∧
    ∃ L E : Matrix X X ℂ,
      (globalBlocks (fun _ : Λ => globalShiftJointField T U)).map τ =
        globalBlocks (fun _ : Λ => globalShiftJoint T Z) + L + E ∧
      L.rank ≤ loss ∧ ∀ i j, ‖E i j‖ ≤ δ := by
  intro X loss
  obtain ⟨L,E,he,hl,hsmall⟩ := globalShift_lift Λ T τ U Z hB hε hz h
  refine ⟨?_, L,E,he,hl,fun i j => (hsmall i j).trans hδ⟩
  unfold X
  rw [letterTensorCard]
  have hb := letterTensorRankBudget (q := Fintype.card Λ * Fintype.card T)
    (c := 1) (a := s) (u := loss) hr ht hd (by simpa using hs) (by unfold loss; simp only [mul_assoc, le_refl])
  simpa using hb

end Q484.PositiveSection
