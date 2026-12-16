import Q484.Spectral.PlacedRestrictionCost

namespace Q484.Spectral
noncomputable section
open Real
open scoped Classical
attribute [local instance] FixedPorts.positive
variable {X : Type} [Fintype X] {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (E Z G : CellArray c ℝ) (l u : ℝ)
  (p : GridProfile r R l u) (sites : (Fin r → Fin R) → Fin r → X)

def latticeBlockCost (H : OrdinarySystem X) (D : X → Type) [∀ x, Fintype (D x)]
    (V : (∀ x, D x) → ℂ) (a : ℝ) (cost : (Fin r → Fin R) → ℝ) :=
  placedRestrictionCostWith H sites (latticeBlockAlphabet P)
    (latticeCellBlock c E Z G l u p) D V a cost

end
end Q484.Spectral

