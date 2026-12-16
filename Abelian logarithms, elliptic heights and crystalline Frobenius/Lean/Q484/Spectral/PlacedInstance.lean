import Q484.Spectral.SystemIncidence

namespace Q484.Spectral.OrdinarySystem
open scoped Classical
variable {S I : Type} [Fintype S] [Fintype I] (G : OrdinarySystem S)
  (p : I → S) (D : I → Type) [∀ i, Fintype (D i)]

theorem placedNonneg (T : (∀ i, D i) → ℂ) : 0 ≤ G.placed p D T :=
  G.nonneg _ _

theorem placeExplicit (E : S → Type) [∀ i, Fintype (E i)]
    [F : ∀ i, Fintype (incidenceBasis p D i)]
    (X : ∀ i, Matrix (E i) (incidenceBasis p D i) ℂ) (T : (∀ i, D i) → ℂ) :
    G.value E (contractSites X (incidenceTensor p D T)) ≤ G.placed p D T := by
  have h := G.place p D E X T
  have eq : ∀ F' : ∀ i, Fintype (incidenceBasis p D i),
      @contractSites S _ E (incidenceBasis p D) F X (incidenceTensor p D T) =
        @contractSites S _ E (incidenceBasis p D) F' X (incidenceTensor p D T) := by
    intro F'
    rw [Subsingleton.elim F F']
  exact (congrArg (G.value E) (eq _)).le.trans h

end Q484.Spectral.OrdinarySystem
