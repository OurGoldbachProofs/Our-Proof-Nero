import Q484.Spectral.LatticeProfileExpand
import Q484.Spectral.LatticeCellFamily
import Q484.Spectral.SweepCells

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R n N : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (e : Fin (R*N) ≃ (Fin r → Fin R) × Fin (R^3))
  (E Z G : CellArray c ℝ) (l u : ℝ) (w : latticeDraw c seq)

def latticeCellPorts (i : latticeFillings (chamberPorts P c)) (o : Fin r → Fin R)
    (s : Fin r) (k : Fin (R^3)) : latticeSiteAlphabet P s :=
  (latticeCellEquiv c).symm
    ((fun a j => i.2.2 a k (cellCheck (Finset.mem_erase.mp j.property).2 o) j),
      fun a => i.2.1 a k (cellCheck (c.mem a) o)) s

def latticeCellBlock (p : GridProfile r R l u) (o : Fin r → Fin R) :=
  ∑ t ∈ sweepLocalWords (Fin (R^3)) (p.val o),
    sweepCellTensor (latticeSiteAlphabet P) (latticeCellFamily c E Z G o) t

theorem latticeCellBlock_apply (p : GridProfile r R l u)
    (i : latticeFillings (chamberPorts P c)) (o : Fin r → Fin R) :
    latticeCellBlock c E Z G l u p o (latticeCellPorts c i o) =
      latticeProfileCell c E Z G l u p i o := by
  simp only [latticeCellBlock, Finset.sum_apply, sweepCellTensor, siteProduct, latticeProfileCell]
  refine Finset.sum_congr rfl fun t _ => Finset.prod_congr rfl fun k _ => ?_
  unfold latticeCellFamily latticeCellPorts
  rw [latticeCellArray_entry]
  split_ifs <;> rfl

theorem latticeCellContraction (p : GridProfile r R l u)
    (x : latticeOutputs (chamberPorts P c)) (y : latticeInputs (chamberPorts P c)) :
    latticeProfileTensor c seq e E Z G l u w p x y =
      ∑ i : latticeFillings (chamberPorts P c),
        (latticeSignedCoeff (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
          (latticeSignBits c seq w) x y i : ℂ) *
        ∏ o, latticeCellBlock c E Z G l u p o (latticeCellPorts c i o) := by
  simp only [latticeCellBlock_apply, latticeProfileExpand]

end
end Q484.Spectral
