import Q484.Spectral.PlacedProduct
import Q484.Spectral.PlacedBlock
import Q484.Spectral.PlacedMono

namespace Q484.Spectral.OrdinarySystem
open scoped Classical

variable {S I : Type} [Fintype S] [Fintype I] (G : OrdinarySystem S) (p : I → S)

theorem placedUnit (c : ℂ) (hc : c ≠ 0) :
    G.placed p (fun _ => Unit) (fun _ => c) = 1 := by
  let e : ∀ s, incidenceBasis p (fun _ => Unit) s ≃ Unit := fun _ =>
    ⟨fun _ => (), fun _ _ => (), fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
  exact (G.relabel (D := incidenceBasis p (fun _ => Unit)) (E := fun _ => Unit)
    e (fun _ => c)).trans (G.unit c hc)

/-- Surjectivity ensures that the block label can be recovered at every
site. The value is the original system evaluated after grouping the legs. -/
noncomputable def placedOrdinary (hp : Function.Surjective p) : OrdinarySystem I where
  value := G.placed p
  nonneg := by
    intro D _ T
    exact G.nonneg (incidenceBasis p D) (incidenceTensor p D T)
  unit := G.placedUnit p
  mono := by
    intro D E _ _ M V
    exact G.placedMono p M V
  add := G.placedBlock p hp
  mult := G.placedProduct p

@[simp] theorem placedOrdinary_value (hp : Function.Surjective p)
    (D : I → Type) [∀ i, Fintype (D i)] (T : (∀ i, D i) → ℂ) :
    (G.placedOrdinary p hp).value D T = G.placed p D T := rfl

end Q484.Spectral.OrdinarySystem
