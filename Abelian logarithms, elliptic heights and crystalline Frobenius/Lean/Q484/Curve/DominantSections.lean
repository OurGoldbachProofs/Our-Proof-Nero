import Q484.Geometry.AffineEval
import Mathlib

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
attribute [local instance] sectionAlgebra

theorem dominant_appLE_injective {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] (V : Y.Opens) (U : X.Opens) [Nonempty U]
    (h : U ≤ f ⁻¹ᵁ V) : Function.Injective (f.appLE V U h).hom := by
  obtain ⟨⟨x,hx⟩⟩ := (inferInstance : Nonempty U)
  letI : Nonempty V := ⟨⟨f x,h hx⟩⟩
  have cx : closure ({genericPoint X} : Set X) = Set.univ :=
    (IrreducibleSpace.isIrreducible_univ X).closure_genericPoint isClosed_univ
  have cy : closure ({genericPoint Y} : Set Y) = Set.univ :=
    (IrreducibleSpace.isIrreducible_univ Y).closure_genericPoint isClosed_univ
  have gx (a : X) : genericPoint X ⤳ a :=
    specializes_iff_mem_closure.mpr (by rw [cx]; trivial)
  have eq : f (genericPoint X) = genericPoint Y := by
    apply Inseparable.eq
    apply Specializes.antisymm
    · apply specializes_iff_mem_closure.mpr
      refine closure_minimal ?_ isClosed_closure (f.denseRange (genericPoint Y))
      rintro _ ⟨a,rfl⟩
      exact specializes_iff_mem_closure.mp ((gx a).map f.continuous)
    · exact specializes_iff_mem_closure.mpr (by rw [cy]; trivial)
  have hu : genericPoint X ∈ U := (gx x).mem_open U.isOpen hx
  have inj : Function.Injective (f.stalkMap (genericPoint X)).hom := by
    have hh (y : Y) (ey : y = genericPoint Y)
        (g : Y.presheaf.stalk y ⟶ X.presheaf.stalk (genericPoint X)) :
        Function.Injective g.hom := by
      subst y
      exact (show Y.functionField →+* X.functionField from g.hom).injective
    exact hh _ eq _
  intro a b hab
  apply Y.germToFunctionField_injective V
  change X.presheaf.map (homOfLE h).op (f.app V a) =
    X.presheaf.map (homOfLE h).op (f.app V b) at hab
  have he := congrArg (X.presheaf.germ U (genericPoint X) hu) hab
  rw [X.presheaf.germ_res_apply,X.presheaf.germ_res_apply] at he
  have hv : f (genericPoint X) ∈ V := h hu
  have heq : Y.presheaf.germ V _ hv a = Y.presheaf.germ V _ hv b := by
    apply inj
    exact (f.germ_stalkMap_apply V _ hv a).trans (he.trans (f.germ_stalkMap_apply V _ hv b).symm)
  have hg := congrArg (algebraMap (Y.presheaf.stalk (f (genericPoint X))) Y.functionField) heq
  simp only [Scheme.algebraMap_germ_eq_germToFunctionField] at hg
  exact hg

variable {F : Type} [Field F] {X Y : Over (Spec (.of F))}

noncomputable def overSectionMap (f : X ⟶ Y) (V : Y.left.Opens) (U : X.left.Opens)
    (h : U ≤ f.left ⁻¹ᵁ V) : Γ(Y.left,V) →ₐ[F] Γ(X.left,U) where
  toRingHom := (f.left.appLE V U h).hom
  commutes' c := by
    have e : Y.hom.appLE ⊤ V (by simp) ≫ f.left.appLE V U h =
        X.hom.appLE ⊤ U (by simp) := by
      refine (Scheme.Hom.appLE_comp_appLE f.left Y.hom ⊤ V U (by simp) h).trans ?_
      rw [Over.w f]
    exact ConcreteCategory.congr_hom e ((Scheme.ΓSpecIso (.of F)).inv c)

theorem dominant_appLE_independent [IsIntegral X.left] [IsIntegral Y.left]
    (f : X ⟶ Y) [IsDominant f.left] (V : Y.left.Opens) (U : X.left.Opens) [Nonempty U]
    (h : U ≤ f.left ⁻¹ᵁ V) {ι : Type*} {a : ι → Γ(Y.left,V)}
    (ha : AlgebraicIndependent F a) :
    AlgebraicIndependent F (fun j => f.left.appLE V U h (a j)) :=
  ha.map' (f := overSectionMap f V U h) (dominant_appLE_injective f.left V U h)

end Q484.Curve




