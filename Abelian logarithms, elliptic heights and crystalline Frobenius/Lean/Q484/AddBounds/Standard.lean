import Q484.AddBounds.Translation
import Q484.AddGraph.Normalized
import Q484.AddFibre.Standard

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Q484.Main
open Q484.AddGraph
open scoped CategoryTheory.MonObj
namespace Q484.AddBounds

attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem translation_cross {I K : Type} [Field K] [Fintype I] {A : AbelianVariety K}
    (L : Type) [NontriviallyNormedField L] [Algebra K L] [IsUltrametricDist L]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom) :
    translationCross L f := by
  apply translation_from_charts
  intro b hb
  let a := fun t : I × I => ![t.1,b,t.2]
  let D := fun t => Classical.choice (standard_exists A f (a t))
  refine ⟨fun t => (D t).T, fun t => (D t).coord (ratios A f (a t)),
    fun t => standard_gen A f (a t) hf (D t), ?_, ?_⟩
  · exact fun t i j => Q484.AddFibre.standard_cross A f hf (a t) (D t) hb i j
  intro P Y x y z hx hy hz hyb i j hxi hzj
  let u : Fin 3 → (Over.mk (fieldSpecMap K L) ⟶ A.variety) :=
    ![P.toMul,Y.toMul,(P+Y).toMul]
  let w : Fin 3 → I → L := ![x,y,z]
  have hn (r : Fin 3) : Normalized ((u r).left ≫ f) (w r) := by
    fin_cases r
    · exact hx
    · exact hy
    · exact hz
  have hw (r : Fin 3) : w r (a (i,j) r) = 1 := by
    fin_cases r
    · exact hxi
    · exact hyb
    · exact hzj
  obtain ⟨g,_,he⟩ := standard_normalized A f (a (i,j)) (D (i,j)) u w hn hw rfl
  exact ⟨ambientEval ⊤ g trivial, he 0, he 1, he 2⟩

end Q484.AddBounds

