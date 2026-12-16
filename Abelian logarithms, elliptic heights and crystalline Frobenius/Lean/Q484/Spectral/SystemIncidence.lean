import Q484.Spectral.OrdinarySystem
import Q484.Spectral.Incidence
import Q484.Spectral.ScaleChange

namespace Q484.Spectral
open Real
open scoped Classical

variable {S I : Type} [Fintype S] [Fintype I] (G : OrdinarySystem S)
  (p : I → S) (D : I → Type) [∀ i, Fintype (D i)]

noncomputable def OrdinarySystem.placed (T : (∀ i, D i) → ℂ) : ℝ :=
  G.value (incidenceBasis p D) (incidenceTensor p D T)

theorem OrdinarySystem.place (E : S → Type) [∀ i, Fintype (E i)]
    (X : ∀ i, Matrix (E i) (incidenceBasis p D i) ℂ) (T : (∀ i, D i) → ℂ) :
    G.value E (contractSites X (incidenceTensor p D T)) ≤ G.placed p D T :=
  G.mono E (incidenceBasis p D) X _

theorem OrdinarySystem.placedBound (T : (∀ i, D i) → ℂ)
    (P : OrdinarySystem I) (a b cost : ℝ) (ha : 0 < a) (hb : 0 < b)
    (transport : G.placed p D T = P.value D T ^ (b / a))
    (bound : P.value D T ≤ exp (cost * log 2 / b)) :
    G.placed p D T ≤ exp (cost * log 2 / a) := by
  rw [transport]
  exact rescaleSpectrum ha hb (P.nonneg _ _) bound

end Q484.Spectral
