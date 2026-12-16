import Q473Plus.OriginalBridge
import Q473.Main.Uniformisation
import Q473.PrimeBridge.ReindexTorus

namespace Q473Plus
open Q473.Main Q473.ModelBridge Q473.PrimeBridge Q473.Variety
variable {g d : ℕ}

noncomputable def actualCoordinates (analytic : GeometricUniformisation)
    (p : ℕ) [Fact p.Prime] (i : Member g d) :
    LayerCoordinates p (Fin (2*g)) i.variety.Points := by
  apply Classical.choice
  obtain ⟨ι,e,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 i.K).1 i.variety
  exact nonempty_layer_coordinates i.variety ι e p _ (by rw [Fintype.card_fin, i.dimension])

end Q473Plus
