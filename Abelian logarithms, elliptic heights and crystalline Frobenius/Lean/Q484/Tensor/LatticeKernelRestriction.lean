import Q484.Tensor.LocalKernel
import Q484.Tensor.LatticeLocalPorts
import Q484.Tensor.LatticeLocalOutputs
import Q484.Spectral.LatticeProductDef

namespace Q484.Tensor
open Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {r R n N : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (e : Fin (R*N) ≃ (Fin r → Fin R) × Fin (R^3))
  (E Z G : CellArray c ℝ) (l u : ℝ) (w : latticeDraw c seq)
  (p : GridProfile r R l u)

def profileAtChecks (b : ∀ y, latticeBoundaryAlphabet P y) : ℂ :=
  latticeProfileTensor c seq e E Z G l u w p ((latticeLocalOutputs c).symm b).1
    ((latticeLocalOutputs c).symm b).2

theorem latticeKernelRestriction (H : OrdinarySystem ↥(latticeLocations P))
    (K : ∀ y, latticeBoundaryAlphabet P y → latticeLocalInputs c y → ℂ)
    (hK : ∀ (x : latticeOutputs (chamberPorts P c)) (z : latticeInputs (chamberPorts P c))
      (i : latticeFillings (chamberPorts P c)),
      (latticeSignedCoeff (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
        (latticeSignBits c seq w) x z i : ℂ) =
        ∏ y, K y (latticeLocalOutputs c (x,z) y) (latticeLocalEquiv c i y)) :
    H.value (latticeBoundaryAlphabet P) (profileAtChecks c seq e E Z G l u w p) ≤
      H.value (fun y => ∀ o, incidenceBasis (latticeLocation P o) (latticeBlockAlphabet P) y)
        (latticeCellProductTensor c E Z G l u p (latticeLocation P)) := by
  have h := localKernelValue H (latticeLocalEquiv c) (latticeLocalRead c) K
    (latticeCellProductTensor c E Z G l u p (latticeLocation P))
  refine le_trans (le_of_eq (congrArg (H.value (latticeBoundaryAlphabet P)) ?_)) h
  funext b
  unfold profileAtChecks
  rw [latticeCellContraction]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · have he := hK ((latticeLocalOutputs c).symm b).1 ((latticeLocalOutputs c).symm b).2 i
    simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using he
  unfold latticeCellProductTensor siteProduct incidenceTensor
  refine Finset.prod_congr rfl fun o _ => ?_
  apply congrArg (latticeCellBlock c E Z G l u p o)
  funext s
  exact (latticeLocalRead_eq c i o s).symm

end
end Q484.Tensor
