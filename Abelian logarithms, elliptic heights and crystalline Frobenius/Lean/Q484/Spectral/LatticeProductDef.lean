import Q484.Spectral.LatticeCellContraction
import Q484.Spectral.SystemIncidence
import Q484.Spectral.SweepUniformSum

namespace Q484.Spectral
noncomputable section
open Real
open scoped Classical
attribute [local instance] FixedPorts.positive

variable {X : Type} [Fintype X]
variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (E Z G : CellArray c ℝ) (l u : ℝ)
  (p : GridProfile r R l u) (sites : (Fin r → Fin R) → Fin r → X)

abbrev latticeBlockAlphabet (P : J → FixedPorts r R) (s : Fin r) :=
  Fin (R^3) → latticeSiteAlphabet P s

def latticeCellProductTensor :=
  siteProduct (fun o => incidenceTensor (sites o) (latticeBlockAlphabet P)
    (latticeCellBlock c E Z G l u p o))

end
end Q484.Spectral

