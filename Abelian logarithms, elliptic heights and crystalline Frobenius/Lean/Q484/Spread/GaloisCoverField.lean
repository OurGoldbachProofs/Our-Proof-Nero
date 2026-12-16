import Q484.Spread.Group
import Mathlib.FieldTheory.Normal.Defs

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q484.Spread
open Q484.Geometry
noncomputable section
variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Normal F K]

theorem conjugateRingMaps (a b : K →+* L)
    (h : ∀ x : F, a (algebraMap F K x) = b (algebraMap F K x)) :
    ∃ σ : K ≃ₐ[F] K, ∀ x : K, a (σ x) = b x := by
  let : Algebra K L := a.toAlgebra
  let : Algebra F L := (a.comp (algebraMap F K)).toAlgebra
  let : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq' rfl
  let φ : K →ₐ[F] L := { b with commutes' := fun x => (h x).symm }
  refine ⟨φ.restrictNormal' K, fun x => ?_⟩
  exact φ.restrictNormal_commutes K x

theorem conjugateSpecMaps (a b : Spec (.of L) ⟶ Spec (.of K))
    (h : a ≫ fieldSpecMap F K = b ≫ fieldSpecMap F K) :
    ∃ σ : K ≃ₐ[F] K, a ≫ Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) = b := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  change Spec.map a ≫ Spec.map (CommRingCat.ofHom (algebraMap F K)) =
    Spec.map b ≫ Spec.map (CommRingCat.ofHom (algebraMap F K)) at h
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at h
  obtain ⟨σ,hσ⟩ := conjugateRingMaps (F := F) (K := K) (L := L) a.hom b.hom
    (fun x => ConcreteCategory.congr_hom h x)
  refine ⟨σ, ?_⟩
  rw [← Spec.map_comp, Spec.map_inj]
  ext x
  exact hσ x

end
end Q484.Spread
