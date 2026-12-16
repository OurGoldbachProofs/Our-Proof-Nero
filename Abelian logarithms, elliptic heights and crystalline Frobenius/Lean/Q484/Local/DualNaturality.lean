import Q484.Local.DualTranslate
import Q484.Geometry.Translations

open CategoryTheory AlgebraicGeometry Q484.Geometry TrivSqZeroExt
open scoped CategoryTheory.MonObj

namespace Q484.Local
noncomputable section
universe u
variable {K R S : Type u} [Field K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)

def dualChartMap : DualNumber R →+* DualNumber S where
  toFun a := (f a.fst, f a.snd)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_add' a b := TrivSqZeroExt.ext (map_add f a.fst b.fst) (map_add f a.snd b.snd)
  map_mul' a b := by
    refine TrivSqZeroExt.ext (map_mul f a.fst b.fst) ?_
    change f (a.fst * b.snd + a.snd * b.fst) =
      f a.fst * f b.snd + f a.snd * f b.fst
    rw [map_add, map_mul, map_mul]

def chartPull : Over.mk (chartBase K S) ⟶ Over.mk (chartBase K R) :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫ chartBase K R = chartBase K S
    unfold chartBase
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext k
    exact f.commutes k)

theorem dualChartMap_proj :
    Spec.map (CommRingCat.ofHom (dualChartMap f)) ≫ dualProjection R =
      dualProjection S ≫ Spec.map (CommRingCat.ofHom f.toRingHom) := by
  unfold dualProjection
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  · rfl
  · exact map_zero f

def dualChartPull : dualChartSource K S ⟶ dualChartSource K R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (dualChartMap f))) (by
    change Spec.map (CommRingCat.ofHom (dualChartMap f)) ≫ dualProjection R ≫
      chartBase K R = dualProjection S ≫ chartBase K S
    rw [← Category.assoc, dualChartMap_proj, Category.assoc]
    exact congrArg (fun g => dualProjection S ≫ g) (Over.w (chartPull f)))

theorem dualChartPull_proj :
    dualChartPull f ≫ dualChartProj K R = dualChartProj K S ≫ chartPull f := by
  apply Over.OverMorphism.ext
  exact dualChartMap_proj f

theorem dualChartPull_scalar :
    dualChartPull f ≫ dualChartScalar K R = dualChartScalar K S := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (dualChartMap f)) ≫
    Spec.map (CommRingCat.ofHom (dualScalarMap K R)) =
      Spec.map (CommRingCat.ofHom (dualScalarMap K S))
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  · exact f.commutes a
  · exact f.commutes 0
  · exact f.commutes 0
  · exact f.commutes 1

variable {A : Over (Spec (.of K))} [GrpObj A]

/-- Substitution along an arbitrary affine K-morphism commutes with
infinitesimal translation, even for a non-reduced test algebra. -/
theorem dualTranslate_natural (x : Over.mk (chartBase K R) ⟶ A)
    (t : dualFieldSource K ⟶ A) :
    dualChartPull f ≫ dualTranslate x t = dualTranslate (chartPull f ≫ x) t := by
  unfold dualTranslate
  rw [MonObj.comp_mul, ← Category.assoc, dualChartPull_proj, Category.assoc,
    ← Category.assoc (dualChartPull f), dualChartPull_scalar]

/-- Right infinitesimal translation commutes with any left translation. -/
theorem dualTranslate_left (x y : Over.mk (chartBase K R) ⟶ A)
    (t : dualFieldSource K ⟶ A) :
    dualTranslate (y * x) t = (dualChartProj K R ≫ y) * dualTranslate x t := by
  unfold dualTranslate
  rw [MonObj.comp_mul, mul_assoc]

theorem dualTranslate_constant (x : Over.mk (chartBase K R) ⟶ A)
    (y : Over.mk (𝟙 (Spec (.of K))) ⟶ A) (t : dualFieldSource K ⟶ A) :
    dualTranslate ((chartBaseArrow K R ≫ y) * x) t =
      (dualChartProj K R ≫ chartBaseArrow K R ≫ y) * dualTranslate x t :=
  dualTranslate_left x _ t

end
end Q484.Local
