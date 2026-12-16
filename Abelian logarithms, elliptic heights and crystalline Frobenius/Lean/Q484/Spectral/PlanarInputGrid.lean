import Q484.Spectral.ProductGrid
import Q484.Tensor.ProjectionPlanar

namespace Q484.Spectral
open Q484.Tensor
open scoped Classical
noncomputable section

def planarInputOfGrid {Γ : Type*} [Nonempty Γ]
    (system : Γ → WholePlane (finiteHullExtension δ))
    (shared : ∀ γ, (system γ).diagonals)
    (support : ∀ γ, (system γ).supportLaw)
    (grid : productGridSamples system) : PlanarInput Γ := by
  refine projectionPlanar system shared support
    (Q484.Tensor.productComparison.full (productComparisonOfGrid system ?_ grid))
  intro S _ p hp ap γ i j A _ _
  have pair : ∀ x y, finiteHullExtension δ {x,y} =
      (cartesianLength x y + cartesianLength y x)/2 := by
    intro x y
    rw [finiteHullExtension_eq δ δ_hull {x,y} (by simp) (by simp), δ_pair]
  exact ((system γ).allWires_of_diagonals (shared γ) pair S p hp ap
    (fun b : Bool => if b then j else i) A Fintype.card_pos).2.le

end
end Q484.Spectral
