import Q484.Tensor.LatticeKernelRestriction
import Q484.Tensor.LatticeLocalCoeff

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

theorem latticeProfileRestriction (H : OrdinarySystem ↥(latticeLocations P)) :
    H.value (latticeBoundaryAlphabet P) (profileAtChecks c seq e E Z G l u w p) ≤
      H.value (fun y => ∀ o, incidenceBasis (latticeLocation P o) (latticeBlockAlphabet P) y)
        (latticeCellProductTensor c E Z G l u p (latticeLocation P)) := by
  exact latticeKernelRestriction c seq e E Z G l u w p H
    (latticeLocalCoeff c seq w) (latticeLocalCoeff_prod c seq w)

end
end Q484.Tensor
