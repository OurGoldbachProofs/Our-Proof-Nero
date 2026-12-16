import Q484.Spectral.SystemIncidence
import Q484.Spectral.SweepGridMatrix

namespace Q484.Spectral
open Real
open scoped Classical

theorem meshPlacedCost {S I X Y : Type} [Fintype S] [Fintype I]
    (p : I → S) (D : I → Type) [∀ i, Fintype (D i)]
    (e : (∀ i, D i) ≃ X × Y) (K : OrdinarySystem S)
    (b : ℝ) (V : X → Y → ℂ) (F : ∀ s, Fintype (incidenceBasis p D s)) :
    @gridMatrixCost S X Y (incidenceBasis p D) ((incidenceEquiv p D).symm.trans e)
      _ F K b V =
    b * (log (K.placed p D (gridReindex e V)) / log 2) := by
  revert F
  let F₀ := fun s => (inferInstance : Fintype (incidenceBasis p D s))
  intro F
  have he : F = F₀ :=
    Subsingleton.elim _ _
  subst F
  rfl

end Q484.Spectral

