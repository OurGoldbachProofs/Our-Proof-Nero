import Q484.Spectral.LatticeLocalValue
import Q484.Spectral.LatticeCheckDraw

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R n m : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (e : Fin m ≃ (Fin r → Fin R) × Fin (R^3))

set_option maxHeartbeats 1000000 in
theorem latticeLocalValue_checks (E : CellArray c ℂ) (s : Finset (Fin m))
    (w : latticeDraw c seq) (f : latticeEdgeAssignment P) :
    let z := latticeEdgeWords P c (latticeCellPerm c seq w) f
    (∏ a, ∏ k, ∏ y : ↥(reachedChecks R (P a).sites),
      latticeLocalValue c seq e E s w f (seq.symm (sweepCheckNode k a y))) =
      latticeIndependentChecks (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
        z.1 z.2 := by
  intro z
  unfold latticeIndependentChecks
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun k _ =>
    Finset.prod_congr rfl fun y _ => ?_
  unfold latticeLocalValue latticeMaskedVertex
  rw [sweepNodeSeq_check e seq (seq.symm (sweepCheckNode k a y)) k a y (seq.apply_symm_apply _)]
  rw [latticeVertex_check, latticeVertex_check]
  exact latticeCheckMatrix_draw c seq w a k y f

end
end Q484.Spectral

