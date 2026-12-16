import Q484.Arch.ShiftedJet
import Q484.Tensor.Rank

namespace Q484.General
open Q484.Arch

/-- Pass a single ideal jet decomposition through the arithmetic approximation. -/
theorem jet_split {K I X : Type} [Field K] [DecidableEq I] [Fintype X] [DecidableEq X]
    {d : ℕ} (T : Finset (Fin d → ℕ)) (idx : X ≃ I × ↥T) (p : Equiv.Perm I)
    (b : I → (Fin d → ℕ) → ℂ) (bad : Finset I)
    (ψ : K →+* ℂ) (Z : Matrix X X K) (U₀ : Matrix X X ℂ)
    {M err : ℕ} {α B : ℝ}
    (hZ : ∃ M₀ E₀ : Matrix X X ℂ, Z.map ψ = shiftedJet T idx p b + M₀ + E₀ ∧
      M₀.rank ≤ bad.card * T.card ∧ ∀ i j, ‖E₀ i j‖ ≤ (1/2 : ℝ)^(M/4))
    (split : ∃ L E : Matrix X X ℂ, (shiftedJet T idx p b).map (RingHom.id ℂ) = U₀ + L + E ∧
      L.rank ≤ err ∧ (∀ i j, ‖U₀ i j‖ ≤ B) ∧ ∀ i j, ‖E i j‖ ≤ α) :
    ∃ L E : Matrix X X ℂ, Z.map ψ = U₀ + L + E ∧
      L.rank ≤ err + bad.card * T.card ∧ (∀ i j, ‖U₀ i j‖ ≤ B) ∧
      ∀ i j, ‖E i j‖ ≤ α + (1/2 : ℝ)^(M/4) := by
  obtain ⟨M₀,E₀,h₀,hr₀,he₀⟩ := hZ
  obtain ⟨L,E,hs,hr,hU,he⟩ := split
  change shiftedJet T idx p b = U₀ + L + E at hs
  refine ⟨L + M₀,E + E₀,?_,(Q484.Tensor.rankSumBound _ _).trans
    (Nat.add_le_add hr hr₀),hU,?_⟩
  · rw [h₀,hs]
    abel
  · intro i j
    exact (norm_add_le _ _).trans (add_le_add (he i j) (he₀ i j))

end Q484.General
