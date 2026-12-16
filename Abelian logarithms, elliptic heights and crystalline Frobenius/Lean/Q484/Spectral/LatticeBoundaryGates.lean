import Q484.Spectral.LatticeCellDraw
import Q484.Spectral.LatticeFreeSum
import Q484.Spectral.LatticeFrontier

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {r R n : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)
    (w : ∀ i : Fin n, nodeDraw (latticeStop c seq) (fun e => ZMod (P e.1).m) i)
    (f : latticeEdgeAssignment P)

theorem latticeInputGate (y : latticeInputs (chamberPorts P c)) :
    portGate ((fun e : latticeCut c seq 0 => f e.val) =
      (latticeFrontierInputs c seq ord).symm y) =
    latticeInputProduct (chamberPorts P c)
      (readFree (chamberPorts P c) (latticeEdgeWords P c (latticeCellPerm c seq w) f).2) y := by
  rw [latticeInputProduct_eq, ← Equiv.apply_eq_iff_eq_symm_apply]
  rfl

theorem latticeOutputGate (x : latticeOutputs (chamberPorts P c)) :
    portGate ((fun e : latticeCut c seq n => f e.val) =
      (latticeFrontierOutputs c seq ord).symm x) =
    latticeOutputProduct (chamberPorts P c)
      (latticeEdgeWords P c (latticeCellPerm c seq w) f).1 x := by
  let input := readFree (chamberPorts P c) (latticeEdgeWords P c (latticeCellPerm c seq w) f).2
  have h : latticeOutput (chamberPorts P c) input
      (latticeEdgeWords P c (latticeCellPerm c seq w) f).1 =
      latticeFrontierOutputs c seq ord (fun e => f e.val) := by
    funext a k y
    let z : ↥(reachedChecks R (P a).sites) := ⟨y.val,(Finset.mem_sdiff.mp y.property).1⟩
    change latticeCellPerm c seq w a k z (f ⟨a,k,z,⟨c.star a,c.mem a⟩⟩) =
      f ⟨a,k,z,⟨c.star a,c.mem a⟩⟩
    rw [latticeCellPerm_free c seq w a k z y.property]
    rfl
  rw [latticeOutputProduct_eq _ input, h, ← Equiv.apply_eq_iff_eq_symm_apply]

theorem latticeInputGate_frontier (y : latticeFrontierWords c seq 0) :
    portGate ((fun e : latticeCut c seq 0 => f e.val) = y) =
    latticeInputProduct (chamberPorts P c)
      (readFree (chamberPorts P c) (latticeEdgeWords P c (latticeCellPerm c seq w) f).2)
      (latticeFrontierInputs c seq ord y) := by
  rw [← latticeInputGate c seq ord w f, Equiv.symm_apply_apply]

theorem latticeOutputGate_frontier (x : latticeFrontierWords c seq n) :
    portGate ((fun e : latticeCut c seq n => f e.val) = x) =
    latticeOutputProduct (chamberPorts P c)
      (latticeEdgeWords P c (latticeCellPerm c seq w) f).1
      (latticeFrontierOutputs c seq ord x) := by
  rw [← latticeOutputGate c seq ord w f, Equiv.symm_apply_apply]

end
end Q484.Spectral
