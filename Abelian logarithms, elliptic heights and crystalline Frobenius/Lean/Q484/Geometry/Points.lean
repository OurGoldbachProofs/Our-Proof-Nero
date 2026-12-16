import Mathlib

/-! Rational points in the slice of schemes and scalar extension for §1. -/
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry

noncomputable section

universe u

variable {S : Scheme.{u}} (A : Over S) [GrpObj A] [IsCommMonObj A]

/-- Points parametrized by an S-scheme, written additively. -/
abbrev schemePoints (T : Over S) := Additive (T ⟶ A)

abbrev schemePointsGroup (T : Over S) : AddCommGroup (schemePoints A T) := inferInstance

def restrictPoints {T U : Over S} (f : U ⟶ T) :
    schemePoints A T →+ schemePoints A U where
  toFun x := Additive.ofMul (f ≫ x.toMul)
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one (M := A) f)
  map_add' x y := congrArg Additive.ofMul (MonObj.comp_mul f x.toMul y.toMul)

omit [IsCommMonObj A] in
theorem restrictPoints_injective {T U : Over S} (f : U ⟶ T) [Epi f.left] :
    Function.Injective (restrictPoints A f) := by
  intro x y h
  have e : f ≫ x.toMul = f ≫ y.toMul := congrArg Additive.toMul h
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  apply (cancel_epi f.left).mp
  exact congrArg (fun g : U ⟶ A => g.left) e

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

abbrev fieldSpecMap : Spec (.of L) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

theorem fieldSpecMap_epi : Epi (fieldSpecMap K L) := by
  have h : Flat (fieldSpecMap K L) ∧ Surjective (fieldSpecMap K L) := by
    apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).mpr
    change (algebraMap K L).FaithfullyFlat
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  obtain ⟨_, _⟩ := h
  exact Flat.epi_of_flat_of_surjective _

abbrev fieldPointArrow :
    Over.mk (fieldSpecMap K L) ⟶ Over.mk (𝟙 (Spec (.of K))) :=
  Over.homMk (fieldSpecMap K L) (Category.comp_id _)

variable (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]

theorem fieldPoints_injective :
    Function.Injective (restrictPoints B (fieldPointArrow K L)) := by
  have : Epi (fieldPointArrow K L).left := fieldSpecMap_epi K L
  exact restrictPoints_injective B _

end

end Q484.Geometry
