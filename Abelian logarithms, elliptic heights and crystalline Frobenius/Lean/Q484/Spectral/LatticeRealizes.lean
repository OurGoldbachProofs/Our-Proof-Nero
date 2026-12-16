import Q484.Spectral.LatticeSweepValue
import Q484.Spectral.LatticeVertex
import Q484.Spectral.LatticeFrobenius
import Q484.Spectral.LatticeFrontier
import Q484.Spectral.SweepMaskedFactors
import Q484.Spectral.SweepTransport

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

private theorem transferRealizes {κ κ' F F' M W : Type}
    {fi : Fintype κ} {di : DecidableEq κ} {fo : Fintype F}
    [Fintype κ'] [DecidableEq κ'] [Fintype F']
    {ε : ℝ} {p q : M → ℕ} {V : M → W → Matrix F κ ℂ}
    (h : @SweepRealizes κ F M W fi di fo ε p q V) (rows : F' ≃ F) (cols : κ' ≃ κ) :
    SweepRealizes ε p q (fun m w => (V m w).submatrix rows cols) :=
  @SweepRealizes.transport κ κ' F F' M W fi di _ _ fo _ ε p q V h rows cols

private theorem transferContract {κ κ' F F' M W H J : Type}
    {fi : Fintype κ} {di : DecidableEq κ} {fo : Fintype F}
    {fh : Fintype H} {fj : Fintype J}
    [Fintype κ'] [DecidableEq κ'] [Fintype F']
    {ε : ℝ} {p q : M → ℕ} {V : M → W → F → κ → H → J → ℂ}
    (h : @SweepRealizes κ F M W fi di fo ε p q
      (fun s => @sweepContract W F κ H J fh fj (V s)))
    (rows : F' ≃ F) (cols : κ' ≃ κ) (fh' : Fintype H) (fj' : Fintype J) :
    SweepRealizes ε p q (fun m w =>
      (@sweepContract W F κ H J fh' fj' (V m) w).submatrix rows cols) := by
  rw [Subsingleton.elim fh' fh, Subsingleton.elim fj' fj]
  exact transferRealizes h rows cols

private theorem transferRatio {ι κ : Type} [fi : Fintype ι] [fk : Fintype κ]
    {Y E : Matrix ι κ ℂ} {ε : ℝ}
    (h : Real.sqrt (frobeniusSq E) / Real.sqrt (frobeniusSq Y) = ε)
    (fi' : Fintype ι) (fk' : Fintype κ) :
    Real.sqrt (@frobeniusSq ι κ fi' fk' E) / Real.sqrt (@frobeniusSq ι κ fi' fk' Y) = ε := by
  rw [Subsingleton.elim fi' fi, Subsingleton.elim fk' fk]
  exact h

variable {r R n m : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)
  (e : Fin m ≃ (Fin r → Fin R) × Fin (R^3))
  (E : Matrix (cellRows c) (∀ a, ZMod (P a).m) ℂ)

set_option maxHeartbeats 600000 in
theorem latticeRealizes (ε : ℝ)
    (he : Real.sqrt (frobeniusSq E) / Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε) :
    SweepRealizes ε Finset.card (fun s => m - s.card) (latticeSweepValue c seq ord e E) := by
  have hh : ∀ i j, sweepNodeSeq e seq i = .inr j →
      Real.sqrt (frobeniusSq (latticeVertex c seq E i)) /
        Real.sqrt (frobeniusSq (latticeVertex c seq (latticeCellMatrix c) i)) = ε := by
    intro i j hj
    obtain ⟨⟨k,o | ⟨a,y⟩⟩,rfl⟩ := seq.symm.surjective i
    · change Real.sqrt (frobeniusSq (latticeVertex c seq E (seq.symm (sweepCellNode k o)))) /
        Real.sqrt (frobeniusSq (latticeVertex c seq (latticeCellMatrix c)
          (seq.symm (sweepCellNode k o)))) = ε
      rw [latticeVertex_cell, latticeVertex_cell]
      exact latticeCellReindex_epsilon c seq k o E he
    · rw [sweepNodeSeq_check e seq _ k a y (seq.apply_symm_apply _)] at hj
      contradiction
  have hh₁ := sweepMaskedFactors (latticeStart c seq) (latticeStop c seq)
    (fun edge => latticeStart_lt_stop c seq edge ord) (fun edge => ZMod (P edge.1).m)
    (sweepNodeSeq e seq) (latticeVertex c seq (latticeCellMatrix c)) (latticeVertex c seq E)
    ε (latticeVertex_signed c seq) (by
      intro i j hj
      exact transferRatio (hh i j hj) _ _)
  unfold latticeSweepValue latticeMaskedVertex
  refine transferContract hh₁ (latticeFrontierOutputs c seq ord).symm
    (latticeFrontierInputs c seq ord).symm _ _

end
end Q484.Spectral





