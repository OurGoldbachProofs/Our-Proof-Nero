import Q484.AddFibre.Fibre
import Q484.AddFibre.Cross

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.AddFibre
noncomputable section

attribute [local instance] sectionAlgebra
variable {K I : Type} [Field K] {T V A : Over (Spec (.of K))}
    [GrpObj A] [IsAffine T.left] [IsAffine V.left]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem graph_cross_mem (a : A.left ⟶ space I K)
    (x z : T ⟶ A) (y : T ⟶ V) (f : V ⟶ A) (e : fieldSource K ⟶ V)
    (he : e ≫ f = 1) (h : x * (y ≫ f) = z)
    (g : I → Γ(V.left, ⊤)) (hg : Function.Surjective (MvPolynomial.aeval (R := K) g))
    (i j : I) (hi : ⊤ ≤ (x.left ≫ a) ⁻¹ᵁ U K i) (hj : ⊤ ≤ (z.left ≫ a) ⁻¹ᵁ U K j)
    (k l : I) :
    ratioAt (x.left ≫ a) i hi k * ratioAt (z.left ≫ a) j hj l -
      ratioAt (x.left ≫ a) i hi l * ratioAt (z.left ≫ a) j hj k ∈ fibreIdeal y e g := by
  apply (fibreIdeal_mem_iff y e g hg _).mpr
  intro Q q hq
  have hxz := zero_fibre_eq he h q hq
  have hh : q.left ≫ x.left ≫ a = q.left ≫ z.left ≫ a := by
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (fun t : Q ⟶ A => t.left ≫ a) hxz
  have hi' : ⊤ ≤ (q.left ≫ x.left ≫ a) ⁻¹ᵁ U K i := by
    intro t _
    exact hi (show q.left t ∈ (⊤ : T.left.Opens) from trivial)
  have hj' : ⊤ ≤ (q.left ≫ z.left ≫ a) ⁻¹ᵁ U K j := by
    intro t _
    exact hj (show q.left t ∈ (⊤ : T.left.Opens) from trivial)
  rw [map_sub, map_mul, map_mul, ratioAt_comp _ i hi k q.left hi',
    ratioAt_comp _ j hj l q.left hj', ratioAt_comp _ i hi l q.left hi',
    ratioAt_comp _ j hj k q.left hj']
  exact ratioAt_cross_eq _ _ hh i j hi' hj' k l

end
end Q484.AddFibre
