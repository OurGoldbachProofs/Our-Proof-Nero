import Q484.Spectral.OrdinarySystem

namespace Q484.Spectral

theorem OrdinarySystem.zero {S : Type} [Fintype S] (P : OrdinarySystem S)
    (d : S → Type) [∀ i, Fintype (d i)] : P.value d 0 = 0 := by
  let V : Empty → (∀ i, d i) → ℂ := fun _ => 0
  have h := P.mono d (fun i => Empty × d i) (foldBlocks Empty d) (blockTensor V)
  rw [contract_blockTensor, P.add d Empty] at h
  exact le_antisymm (by simpa using h) (P.nonneg d 0)

end Q484.Spectral
