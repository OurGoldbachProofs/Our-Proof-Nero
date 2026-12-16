import Q484.Spectral.LatticeCellStage

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive

variable {r R n : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (k : Fin (R ^ 3)) (o : Fin r → Fin R)

@[simp] theorem latticeCellReindex_frobeniusSq
    (V : Matrix (cellRows c) (∀ a, ZMod (P a).m) ℂ) :
    frobeniusSq (latticeCellReindex c seq k o V) = frobeniusSq V := by
  unfold frobeniusSq
  refine Fintype.sum_equiv (latticeCellInputWords c seq k o).symm _ _ fun j => ?_
  exact Fintype.sum_equiv (latticeCellOutputWords c seq k o).symm _ _ fun i => rfl

theorem latticeCellReindex_ratio
    (E Y : Matrix (cellRows c) (∀ a, ZMod (P a).m) ℂ) :
    Real.sqrt (frobeniusSq (latticeCellReindex c seq k o E)) /
      Real.sqrt (frobeniusSq (latticeCellReindex c seq k o Y)) =
      Real.sqrt (frobeniusSq E) / Real.sqrt (frobeniusSq Y) := by
  rw [latticeCellReindex_frobeniusSq, latticeCellReindex_frobeniusSq]

theorem latticeCellReindex_epsilon
    (E : Matrix (cellRows c) (∀ a, ZMod (P a).m) ℂ) {ε : ℝ}
    (he : Real.sqrt (frobeniusSq E) / Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε) :
    Real.sqrt (frobeniusSq (latticeCellReindex c seq k o E)) /
      Real.sqrt (frobeniusSq (latticeCellReindex c seq k o (latticeCellMatrix c))) = ε :=
  (latticeCellReindex_ratio c seq k o E (latticeCellMatrix c)).trans he

end
end Q484.Spectral
