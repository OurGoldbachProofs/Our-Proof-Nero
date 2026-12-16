import Q484.AddGraph.Standard

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddGraph
noncomputable section
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false

variable {I K L : Type} [Field K] [Field L] [Algebra K L] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e] (a : Fin 3 → I)
    (y : Fin 3 → (Over.mk (fieldSpecMap K L) ⟶ A.variety))
    (hy : ∀ r, (y r).left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K (a r))

def pointValues (r : Fin 3) : rings A e a r →ₐ[K] L :=
  ambientEval _ (y r) (hy r)

theorem pointValues_chart (r : Fin 3) :
    chartPull (pointValues A e a y hy r) ≫ chartMap A e a r = y r := by
  apply Over.OverMorphism.ext
  exact ambientEval_fromSpec _ (y r) (hy r) ((affine_U K (a r)).preimage e)

theorem standard_points (D : Standard A e a)
    (y : Fin 3 → (Over.mk (fieldSpecMap K L) ⟶ A.variety))
    (hy : ∀ r, (y r).left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K (a r))
    (hadd : y 0 * y 1 = y 2) :
    ∃ g : Over.mk (fieldSpecMap K L) ⟶ D.T,
      (∀ r, g ≫ D.p r ≫ chartMap A e a r = y r) ∧
      ∀ r j, ambientEval ⊤ g trivial (D.coord (ratios A e a) (r,j)) =
        sectionValue (U K (a r)) (sectionEquiv K (a r) (ratio K (a r) j))
          ((y r).left ≫ e) (hy r) := by
  have hp := pointValues_chart A e a y hy
  obtain ⟨g, hg⟩ := D.liftPoints (pointValues A e a y hy) (by
    rw [hp, hp, hp]
    exact hadd)
  refine ⟨g, ?_, ?_⟩
  · intro r
    rw [← Category.assoc, hg, hp]
  · intro r j
    change ambientEval (A := chartObj A e a r) ⊤ (g ≫ D.p r) trivial
      (chartVars A e a r j) = _
    rw [hg]
    exact (ambientEval_chartPull (pointValues A e a y hy r) (ratios A e a r j)).trans
      (chartEval e (a r) (y r) (hy r) j)

end
end Q484.AddGraph
