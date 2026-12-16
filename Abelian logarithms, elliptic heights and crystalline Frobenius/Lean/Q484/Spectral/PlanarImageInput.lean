import Q484.Spectral.PlanarInputGrid
import Q484.Spectral.ChamberLegFlux
import Q484.Tensor.ProbeOriginalGrid

namespace Q484.Spectral
open Q484.Tensor
open scoped Classical
noncomputable section

/-- Ordinary plane systems and their nonexpansive images.  The two-error
comparison is produced by the lattice construction. -/
def planarImageInput {Γ : Type*} [Nonempty Γ]
    (system : Γ → WholePlane (finiteHullExtension δ))
    (shared : ∀ γ, (system γ).diagonals)
    (support : ∀ γ, (system γ).supportLaw)
    (ok : ProbeImage → Prop) (limits : ProbeImageAxioms ok system)
    (geometry : ImageGeometry ok) (boundary : chamberLegFluxLaw ok) : PlanarInput Γ := by
  refine planarInputOfGrid system shared support (probeOriginalGrid ok system limits shared ?_
    (networkLawOfImages ok system limits geometry (terminalFluxOfLegs ok boundary))
    (finiteHullExtension_eq δ δ_hull))
  intro S _ p hp ap γ i j A _ _
  have pair : ∀ x y, finiteHullExtension δ {x,y} =
      (cartesianLength x y + cartesianLength y x)/2 := by
    intro x y
    rw [finiteHullExtension_eq δ δ_hull {x,y} (by simp) (by simp), δ_pair]
  exact ((system γ).allWires_of_diagonals (shared γ) pair S p hp ap
    (fun b : Bool => if b then j else i) A Fintype.card_pos).2.le

end
end Q484.Spectral
