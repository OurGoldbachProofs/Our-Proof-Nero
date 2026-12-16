import Q484.Spectral.SystemIncidence
import Q484.Spectral.IncidentProduct

namespace Q484.Spectral
open scoped Classical

variable {S I : Type}

/-- Exchange the leg and factor indices separately in each fiber of p. -/
def placedProductEquiv (p : I → S) {J : Type} (D : J → I → Type) (s : S) :
    incidenceBasis p (fun i => ∀ j, D j i) s ≃
      (∀ j, incidenceBasis p (D j) s) where
  toFun x j i := x i j
  invFun y i j := y j i
  left_inv _ := rfl
  right_inv _ := rfl

theorem OrdinarySystem.placedProduct [Fintype S] [Fintype I]
    (G : OrdinarySystem S) (p : I → S) (J : Type) [Fintype J] [DecidableEq J]
    (D : J → I → Type) [∀ j i, Fintype (D j i)]
    (V : ∀ j, (∀ i, D j i) → ℂ) :
    G.placed p (fun i => ∀ j, D j i) (siteProduct V) =
      ∏ j, G.placed p (D j) (V j) := by
  unfold OrdinarySystem.placed
  let W := fun j => incidenceTensor p (D j) (V j)
  rw [← G.mult J (fun j => incidenceBasis p (D j)) W]
  exact G.relabel (D := incidenceBasis p (fun i => ∀ j, D j i))
    (E := fun s => ∀ j, incidenceBasis p (D j) s)
    (placedProductEquiv p D) (siteProduct W)

end Q484.Spectral
