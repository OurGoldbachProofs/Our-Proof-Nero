import Q484.Geometry.Statement
import Q484.AddFibre.Model
import Q484.AddFibre.FromSpec
import Q484.AddGraph.Standard
import Q484.AddGraph.Origin

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Q484.AddGraph
open scoped CategoryTheory.MonObj
namespace Q484.AddFibre
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {K I : Type} [Field K] (A : AbelianVariety K)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom) (a : Fin 3 → I)

theorem chart_top (r : Fin 3) :
    ⊤ ≤ ((chartMap A f a r).left ≫ f) ⁻¹ᵁ U K (a r) :=
  fromSpec_top f (a r) ((affine_U K (a r)).preimage f)

theorem chart_ratio (r : Fin 3) (k : I) :
    ratioAt ((chartMap A f a r).left ≫ f) (a r) (chart_top A f a r) k =
      (Scheme.ΓSpecIso (.of (rings A f a r))).inv (ratios A f a r k) :=
  fromSpec_ratio f (a r) ((affine_U K (a r)).preimage f) k

theorem origin_ratio (u : fieldSource K ⟶ chartObj A f a 1)
    (hu : u ≫ chartMap A f a 1 = A.origin)
    (h : (A.origin.left ≫ f) (⊥ : PrimeSpectrum K) ∈ U K (a 1)) (k : I) :
    (Scheme.ΓSpecIso (.of K)).hom (u.left.appTop
      ((Scheme.ΓSpecIso (.of (rings A f a 1))).inv (ratios A f a 1 k))) =
      sectionValue (U K (a 1)) (sectionEquiv K (a 1) (ratio K (a 1) k))
        (A.origin.left ≫ f) h := by
  have hh : u.left ≫ (chartMap A f a 1).left ≫ f = A.origin.left ≫ f := by
    rw [← Category.assoc]
    exact congrArg (fun t : fieldSource K ⟶ A.variety => t.left ≫ f) hu
  have ht : ⊤ ≤ (u.left ≫ (chartMap A f a 1).left ≫ f) ⁻¹ᵁ U K (a 1) := by
    intro t _
    exact chart_top A f a 1 (show u.left t ∈ (⊤ : (chartObj A f a 1).left.Opens) from trivial)
  rw [← chart_ratio A f a 1 k, ratioAt_comp _ _ _ _ u.left ht]
  have aux (b : Spec (.of K) ⟶ space I K) (hb : b = A.origin.left ≫ f)
      (hm : ⊤ ≤ b ⁻¹ᵁ U K (a 1)) :
      (Scheme.ΓSpecIso (.of K)).hom (ratioAt b (a 1) hm k) =
      sectionValue (U K (a 1)) (sectionEquiv K (a 1) (ratio K (a 1) k))
        (A.origin.left ≫ f) h := by
    subst b
    rfl
  exact aux _ hh ht

include hf in
theorem standard_cross (D : Standard A f a)
    (h : (A.origin.left ≫ f) (⊥ : PrimeSpectrum K) ∈ U K (a 1)) (k l : I) :
    D.coord (ratios A f a) (0,k) * D.coord (ratios A f a) (2,l) -
      D.coord (ratios A f a) (0,l) * D.coord (ratios A f a) (2,k) ∈
      Ideal.span (Set.range fun j => D.coord (ratios A f a) (1,j) -
        algebraMap K Γ(D.T.left, ⊤) (sectionValue (U K (a 1))
          (sectionEquiv K (a 1) (ratio K (a 1) j)) (A.origin.left ≫ f) h)) := by
  obtain ⟨u, hu⟩ := origin_lift A.variety A.origin (f ⁻¹ᵁ U K (a 1))
    ((affine_U K (a 1)).preimage f) h
  have hu' : u ≫ chartMap A f a 1 = A.origin := hu
  have hm := model_cross D f a (ratios A f a) (chart_top A f a) (chart_ratio A f a)
    u hu' (chartVars_gen A f a hf 1) k l
  simp only [origin_ratio A f a u hu' h] at hm
  exact hm

end
end Q484.AddFibre

