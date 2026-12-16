import Q484.Geometry.Chart

open CategoryTheory AlgebraicGeometry
namespace Q484.Geometry
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : Over (Spec (.of K))} (U : A.left.Opens)

/-- The constants used in Local.chartAlgebra, on an arbitrary open. -/
abbrev sectionAlgebra : Algebra K Γ(A.left, U) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appLE ⊤ U (by simp)).hom.toAlgebra

attribute [local instance] sectionAlgebra

theorem sectionAlgebra_fromSpec (hU : IsAffineOpen U) :
    hU.fromSpec ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.left, U))) := by
  change _ = Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appLE ⊤ U (by simp))
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
  exact (IsAffineOpen.SpecMap_appLE_fromSpec A.hom (isAffineOpen_top _) hU _).symm

variable (x : Over.mk (fieldSpecMap K L) ⟶ A) (hx : x.left (⊥ : PrimeSpectrum L) ∈ U)

private theorem evalDomain (hx : x.left (⊥ : PrimeSpectrum L) ∈ U) :
    ⊤ ≤ x.left ⁻¹ᵁ U := by
  intro y _
  change x.left y ∈ U
  rw [show y = (⊥ : PrimeSpectrum L) from Subsingleton.elim (α := PrimeSpectrum L) _ _]
  exact hx

def ambientEval (hx : x.left (⊥ : PrimeSpectrum L) ∈ U) : Γ(A.left, U) →ₐ[K] L where
  toFun s := sectionValue U s x.left hx
  map_add' a b := by unfold sectionValue; rw [map_add, map_add]
  map_mul' a b := by unfold sectionValue; rw [map_mul, map_mul]
  map_one' := by unfold sectionValue; rw [map_one, map_one]
  map_zero' := by unfold sectionValue; rw [map_zero, map_zero]
  commutes' := by
    intro a
    have hw : x.left ≫ A.hom = fieldSpecMap K L := Over.w x
    have h : A.hom.appLE ⊤ U (by simp) ≫ x.left.appLE U ⊤ (evalDomain U x hx) =
        (fieldSpecMap K L).appTop := by
      refine (Scheme.Hom.appLE_comp_appLE x.left A.hom ⊤ U ⊤ (by simp) _).trans ?_
      rw [hw]
      exact Scheme.Hom.appLE_eq_app _ (U := ⊤)
    have he : (Scheme.ΓSpecIso (.of K)).inv ≫
        (A.hom.appLE ⊤ U (by simp) ≫ x.left.appLE U ⊤ (evalDomain U x hx)) ≫
        (Scheme.ΓSpecIso (.of L)).hom = CommRingCat.ofHom (algebraMap K L) := by
      rw [h, fieldSpecMap, Scheme.ΓSpecIso_naturality]
      simp
    exact ConcreteCategory.congr_hom he a

theorem ambientEval_apply (s : Γ(A.left, U)) :
    ambientEval U x hx s = sectionValue U s x.left hx := rfl

theorem ambientEval_fromSpec (hU : IsAffineOpen U) :
    Spec.map (CommRingCat.ofHom (ambientEval U x hx).toRingHom) ≫ hU.fromSpec = x.left := by
  change Spec.map (x.left.appLE U ⊤ (evalDomain U x hx) ≫
    (Scheme.ΓSpecIso (.of L)).hom) ≫ hU.fromSpec = x.left
  rw [Spec.map_comp, Category.assoc]
  have h := IsAffineOpen.SpecMap_appLE_fromSpec (X := Spec (.of L)) x.left hU
    (isAffineOpen_top (Spec (.of L))) (evalDomain U x hx)
  rw [IsAffineOpen.fromSpec_top] at h
  erw [h, ← Scheme.isoSpec_Spec_hom]
  exact Iso.hom_inv_id_assoc _ _

end
end Q484.Geometry
