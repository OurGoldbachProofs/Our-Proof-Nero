import Q484.Spectral.LatticeSweepValue
import Q484.Spectral.LatticeCellDraw
import Q484.Spectral.LatticeSignedSum

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R n m : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (e : Fin m ≃ (Fin r → Fin R) × Fin (R^3))

abbrev CellArray (K : Type) := Matrix (cellRows c) (∀ a, ZMod (P a).m) K

def latticeSample {K : Type} (V : CellArray c K)
    (i : latticeFillings (chamberPorts P c)) (j : Fin m) : K :=
  V (fun a z => i.2.2 a (e j).2 (cellCheck (Finset.mem_erase.mp z.property).2 (e j).1) z)
    (fun a => i.2.1 a (e j).2 (cellCheck (c.mem a) (e j).1))

def latticeLocalValue (E : CellArray c ℂ) (s : Finset (Fin m))
    (w : latticeDraw c seq) (f : latticeEdgeAssignment P) (i : Fin n) : ℂ :=
  latticeMaskedVertex c seq e E s i (fun z => f z.val)
    (legPerm (w i).1 (fun z => f z.val))

set_option maxHeartbeats 1000000 in
theorem latticeLocalValue_cell (E : CellArray c ℂ) (s : Finset (Fin m))
    (w : latticeDraw c seq) (f : latticeEdgeAssignment P) (j : Fin m)
    (input : latticeInputs (chamberPorts P c)) :
    let i := (input, latticeEdgeWords P c (latticeCellPerm c seq w) f)
    latticeLocalValue c seq e E s w f (seq.symm (sweepCellNode (e j).2 (e j).1)) =
      if j ∈ s then latticeSample c e E i j
      else latticeSample c e (latticeCellMatrix c) i j - latticeSample c e E i j := by
  intro i
  unfold latticeLocalValue latticeMaskedVertex
  rw [sweepNodeSeq_cell e seq (seq.symm (sweepCellNode (e j).2 (e j).1)) (e j).2 (e j).1 (seq.apply_symm_apply _)]
  rw [show e.symm ((e j).1, (e j).2) = j from e.symm_apply_apply j,
    latticeVertex_cell, latticeVertex_cell]
  by_cases hj : j ∈ s
  · simp only [sweepMaskedVertex, if_pos hj, latticeCellReindex_draw]
    rfl
  · simp only [sweepMaskedVertex, if_neg hj, Matrix.sub_apply, latticeCellReindex_draw]
    rfl

end
end Q484.Spectral



