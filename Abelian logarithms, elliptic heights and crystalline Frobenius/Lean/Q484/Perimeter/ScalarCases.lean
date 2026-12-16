import Q484.Perimeter.ScalarTheorem
import Q484.Spectral.FullDiagonal

namespace Q484.Perimeter.Scalar
open Q484.Spectral (cartesianLength)
noncomputable section

/-- Complex systems in the main proof provide the three spectral axioms
used in this appendix by forgetting the other operations. -/
def ofComplexSystem {S : Type} [Fintype S] (P : Q484.Spectral.OrdinarySystem S) :
    OrdinarySystem ℂ S where
  value := P.value
  unit := P.unit
  mono := P.mono
  mult := P.mult

variable {Δ : Set (ℝ × ℝ) → ℝ}

def ofComplexPlane (G : Q484.Spectral.WholePlane Δ) : WholePlane ℂ Δ where
  atSites S _ p hp ap := ofComplexSystem (G.atSites S p hp ap)

theorem ofComplexPlane_diagonals (G : Q484.Spectral.WholePlane Δ) (h : G.diagonals) :
    (ofComplexPlane G).diagonals := by
  intro S inst dec p hp ap I hi D f n
  exact h S p hp ap I hi D

theorem rational_perimeter (G : WholePlane ℚ Δ) (diag : G.diagonals)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b) :
    ExternalFlatPrice Δ :=
  perimeter_from_diagonals G diag pos pair

theorem complex_perimeter (G : Q484.Spectral.WholePlane Δ) (diag : G.diagonals)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b) :
    ExternalFlatPrice Δ :=
  perimeter_from_diagonals (ofComplexPlane G) (ofComplexPlane_diagonals G diag) pos pair

end
end Q484.Perimeter.Scalar

#print axioms Q484.Perimeter.Scalar.perimeter_from_diagonals
#print axioms Q484.Perimeter.Scalar.rational_perimeter
#print axioms Q484.Perimeter.Scalar.complex_perimeter
