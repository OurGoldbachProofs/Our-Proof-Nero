import Q484.Geometry.AffineEval
import Q484.Geometry.Zariski
import Q484.Local.DualTranslate

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
namespace Q484.AddGraph
noncomputable section
attribute [local instance] sectionAlgebra

variable {K : Type} [Field K] (A : Over (Spec (.of K)))

/-- The affine chart with its structural morphism over the original field. -/
def originChart (V : A.left.Opens) (hV : IsAffineOpen V) :
    Over.mk (chartBase K Γ(A.left, V)) ⟶ A :=
  Over.homMk hV.fromSpec (sectionAlgebra_fromSpec (A := A) V hV)

theorem origin_lift (e : fieldSource K ⟶ A) (V : A.left.Opens)
    (hV : IsAffineOpen V) (he : pointSupport A e ∈ V) :
    ∃ u : fieldSource K ⟶ Over.mk (chartBase K Γ(A.left, V)),
      u ≫ originChart A V hV = e := by
  have hr : Set.range e.left ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    rw [show z = (⊥ : PrimeSpectrum K) from Subsingleton.elim (α := PrimeSpectrum K) _ _]
    exact he
  let y := IsOpenImmersion.lift hV.fromSpec e.left hr
  have hy : y ≫ hV.fromSpec = e.left := IsOpenImmersion.lift_fac _ _ _
  have hw : y ≫ chartBase K Γ(A.left, V) = 𝟙 (Spec (.of K)) := by
    have hc : hV.fromSpec ≫ A.hom = chartBase K Γ(A.left, V) :=
      sectionAlgebra_fromSpec (A := A) V hV
    rw [← hc, ← Category.assoc, hy]
    exact Over.w e
  refine ⟨Over.homMk y hw, ?_⟩
  exact Over.OverMorphism.ext hy

end
end Q484.AddGraph
