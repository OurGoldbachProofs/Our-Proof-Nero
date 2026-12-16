import Q484.Stopping.SelectedRank19
import Q484.Smooth.GlobalShiftMainSplit

namespace Q484.Stopping
open Q484.Smooth
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

theorem target_shift19 (Λ A R G W : Type) [Fintype Λ] [Fintype A] [Fintype R]
    [DecidableEq R] [Fintype G] [Fintype W] [DecidableEq G] [DecidableEq Λ] [DecidableEq A]
    {K : Type} [Field K] {d J k N m : ℕ} {x : ℝ} {bad : ℕ}
    (fr : W × (Fin k → Fin N) ≃ (R → JetIndex d J × G))
    (hx : 8 ≤ x) (hbad : bad * ⌊x⌋₊^40 ≤ 2 * Fintype.card G)
    (hr : Fintype.card R ≤ ⌈x⌉₊^2) (hk : 0 < k)
    (hedge : (2 * ⌈x⌉₊^19) * (k*m) ≤ N) :
    let s := Fintype.card Λ * (Fintype.card A * (Fintype.card R *
      (bad * (jetIndices d J).card) * Fintype.card (JetIndex d J × G) ^ (Fintype.card R - 1)))
    let edge := fun h => Fintype.card Λ * (Fintype.card A * (Fintype.card W * (N^(k-1)*h)))
    let X := Λ × ((A × (R → G)) × (R → JetIndex d J))
    let r₂ := s + edge (k*m)
    (r₂:ℝ) / Fintype.card X ≤ (x^19)⁻¹ ∧
    ∀ (τ : K →+* ℂ) (u : Fin k → ℤ), (∀ i, (u i).natAbs ≤ m) →
    ∀ (U : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
      (Z : R → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
      (B ε : ℝ), 0 ≤ B → 0 ≤ ε →
    (∀ r i j, ‖Z r i j‖ ≤ B) →
    (∀ r, ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (U r).map τ = Z r + L + E ∧ L.rank ≤ bad * (jetIndices d J).card ∧
      ∀ i j, ‖E i j‖ ≤ ε) →
    ∀ P : Matrix X X ℂ,
      (globalBlocks (fun _ : Λ => globalShiftJoint A Z) - P).rank ≤ edge (∑ i, (u i).natAbs) →
      ∃ L E : Matrix X X ℂ, (globalBlocks (fun _ : Λ => globalShiftJointField A U)).map τ =
        P + L + E ∧ L.rank ≤ r₂ ∧
      ∀ i j, ‖E i j‖ ≤ (Fintype.card R : ℝ) * ε * (B + ε)^(Fintype.card R - 1) := by
  intro s edge X r₂
  obtain ⟨budget,bound⟩ := target_rank19 Λ A R G W fr hx hbad hr hk hedge
  refine ⟨budget,?_⟩
  intro τ u hu U Z B ε hB hε hz h P hP
  obtain ⟨L,E,he,hL,hE⟩ := globalShift_main_split (Λ := Λ) A τ U Z hB hε hz h P hP
  exact ⟨L,E,he,hL.trans (bound u hu),hE⟩

end Q484.Stopping
