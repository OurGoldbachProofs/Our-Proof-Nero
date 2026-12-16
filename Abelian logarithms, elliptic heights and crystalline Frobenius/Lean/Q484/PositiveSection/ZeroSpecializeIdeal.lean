import Q484.PositiveSection.ZeroSpecialize
import Q484.Smooth.Ideal

namespace Q484.PositiveSection
open Q484.Smooth MvPolynomial
open scoped Classical

theorem zeroSpecializeIdeal {n : ℕ} {F R : Type} [Field F] [CommRing R] [Algebra R F]
    (D : Ideal R) (p : MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F)
    (hp : ∀ m, IdealClears D (p.coeff m)) (j : Fin n →₀ ℕ) :
    IdealClears D ((zeroSpecialize p).coeff j) := by
  rw [zeroSpecialize_coeff,← Finset.sum_filter]
  exact IdealClears.sum (fun m _ => hp m)

#print axioms zeroSpecializeIdeal
end Q484.PositiveSection
