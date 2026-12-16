import Q484.AddGraph.Points
import Q484.Main.ProjectiveCoordinates

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.AddGraph
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false

variable {I K L : Type} [Field K] [NormedField L] [Algebra K L] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]

/-- With pivot coordinate one, graph evaluations are the normalized
homogeneous coordinates themselves. -/
theorem standard_normalized (a : Fin 3 → I) (D : Standard A e a)
    (y : Fin 3 → (Over.mk (fieldSpecMap K L) ⟶ A.variety)) (x : Fin 3 → I → L)
    (hx : ∀ r, Normalized ((y r).left ≫ e) (x r)) (ha : ∀ r, x r (a r) = 1)
    (hadd : y 0 * y 1 = y 2) :
    ∃ g : Over.mk (fieldSpecMap K L) ⟶ D.T,
      (∀ r, g ≫ D.p r ≫ chartMap A e a r = y r) ∧
      ∀ r j, ambientEval ⊤ g trivial (D.coord (ratios A e a) (r,j)) = x r j := by
  have hy (r : Fin 3) : inChart ((y r).left ≫ e) (a r) :=
    ((hx r).mem (a r)).mp (by rw [ha]; exact one_ne_zero)
  obtain ⟨g, hg, hval⟩ := standard_points A e a D y hy hadd
  refine ⟨g, hg, fun r j => (hval r j).trans ?_⟩
  have he := (hx r).chart (a r) (hy r) j
  rw [ha, one_mul] at he
  exact he.symm

theorem standard_normalized_exists [Fintype I]
    (y : Fin 3 → (Over.mk (fieldSpecMap K L) ⟶ A.variety)) (hadd : y 0 * y 1 = y 2) :
    ∃ (x : Fin 3 → I → L) (a : Fin 3 → I),
      (∀ r, Normalized ((y r).left ≫ e) (x r)) ∧ (∀ r, x r (a r) = 1) ∧
      ∀ D : Standard A e a, ∃ g : Over.mk (fieldSpecMap K L) ⟶ D.T,
        (∀ r, g ≫ D.p r ≫ chartMap A e a r = y r) ∧
        ∀ r j, ambientEval ⊤ g trivial (D.coord (ratios A e a) (r,j)) = x r j := by
  choose x hx using fun r => normalized_exists ((y r).left ≫ e)
  choose a ha using fun r => (hx r).unit
  exact ⟨x, a, hx, ha, fun D => standard_normalized A e a D y x hx ha hadd⟩

end Q484.AddGraph
