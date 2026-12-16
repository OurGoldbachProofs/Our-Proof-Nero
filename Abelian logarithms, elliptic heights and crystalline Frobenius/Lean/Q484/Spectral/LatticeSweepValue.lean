import Q484.Spectral.LatticeVertex
import Q484.Spectral.LatticeFrobenius
import Q484.Spectral.LatticeFrontier
import Q484.Spectral.SweepVertexStage
import Q484.Spectral.SweepEvaluate
import Q484.Spectral.SweepInputReindex

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R n m : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)
  (e : Fin m ≃ (Fin r → Fin R) × Fin (R^3))
  (E : Matrix (cellRows c) (∀ a, ZMod (P a).m) ℂ)

abbrev latticeDraw := ∀ i : Fin n, nodeDraw (latticeStop c seq)
  (fun e => ZMod (P e.1).m) i

def latticeMaskedVertex (s : Finset (Fin m)) (i : Fin n) :=
  sweepMaskedVertex (sweepNodeSeq e seq i) (latticeVertex c seq (latticeCellMatrix c) i)
    (latticeVertex c seq E i) s

def latticeSweepValue (s : Finset (Fin m)) (w : latticeDraw c seq) :=
  (sweepContract (sweepFactors (latticeStart c seq) (latticeStop c seq)
    (fun e => ZMod (P e.1).m) (latticeMaskedVertex c seq e E s) n le_rfl) w).submatrix
    (latticeFrontierOutputs c seq ord).symm (latticeFrontierInputs c seq ord).symm


end
end Q484.Spectral

