import Q484.Geometry.Points
import Q484.Local.DualOpen

open CategoryTheory AlgebraicGeometry Q484.Geometry TrivSqZeroExt
open scoped CategoryTheory.MonObj

namespace Q484.Local
noncomputable section
universe u
variable (K R : Type u) [Field K] [CommRing R] [Algebra K R]

def dualScalarMap : DualNumber K →+* DualNumber R where
  toFun a := (algebraMap K R a.fst, algebraMap K R a.snd)
  map_zero' := TrivSqZeroExt.ext (map_zero (algebraMap K R)) (map_zero (algebraMap K R))
  map_one' := TrivSqZeroExt.ext (map_one (algebraMap K R)) (map_zero (algebraMap K R))
  map_add' a b := TrivSqZeroExt.ext (map_add (algebraMap K R) a.fst b.fst)
    (map_add (algebraMap K R) a.snd b.snd)
  map_mul' a b := by
    refine TrivSqZeroExt.ext (map_mul (algebraMap K R) a.fst b.fst) ?_
    change algebraMap K R (a.fst * b.snd + a.snd * b.fst) =
      algebraMap K R a.fst * algebraMap K R b.snd +
      algebraMap K R a.snd * algebraMap K R b.fst
    rw [map_add, map_mul, map_mul]

abbrev dualProjection (T : Type u) [CommRing T] :
    Spec (CommRingCat.of (DualNumber T)) ⟶ Spec (CommRingCat.of T) :=
  Spec.map (CommRingCat.ofHom (inlHom T T : T →+* DualNumber T))

abbrev chartBase := Spec.map (CommRingCat.ofHom (algebraMap K R))

theorem dualSection_proj (T : Type u) [CommRing T] :
    dualZeroSection T ≫ dualProjection T = 𝟙 _ := by
  unfold dualZeroSection dualProjection
  rw [← Spec.map_comp]
  change Spec.map (𝟙 (CommRingCat.of T)) = _
  rw [Spec.map_id]

abbrev dualChartSource := Over.mk (dualProjection R ≫ chartBase K R)
abbrev dualFieldSource := Over.mk (dualProjection K)

def dualChartZero : Over.mk (chartBase K R) ⟶ dualChartSource K R :=
  Over.homMk (dualZeroSection R) (by
    change dualZeroSection R ≫ dualProjection R ≫ chartBase K R = chartBase K R
    rw [← Category.assoc, dualSection_proj, Category.id_comp])

def dualFieldZero : Over.mk (𝟙 (Spec (.of K))) ⟶ dualFieldSource K :=
  Over.homMk (dualZeroSection K) (dualSection_proj K)

def dualChartProj : dualChartSource K R ⟶ Over.mk (chartBase K R) :=
  Over.homMk (dualProjection R) rfl

def dualChartScalar : dualChartSource K R ⟶ dualFieldSource K :=
  Over.homMk (Spec.map (CommRingCat.ofHom (dualScalarMap K R))) (by
    change Spec.map (CommRingCat.ofHom (dualScalarMap K R)) ≫ dualProjection K =
      dualProjection R ≫ chartBase K R
    unfold dualProjection chartBase
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    · rfl
    · exact map_zero (algebraMap K R))

def chartBaseArrow : Over.mk (chartBase K R) ⟶ Over.mk (𝟙 (Spec (.of K))) :=
  Over.homMk (chartBase K R) (Category.comp_id _)

theorem dualScalar_square :
    dualChartZero K R ≫ dualChartScalar K R = chartBaseArrow K R ≫ dualFieldZero K := by
  apply Over.OverMorphism.ext
  change dualZeroSection R ≫ Spec.map (CommRingCat.ofHom (dualScalarMap K R)) =
    chartBase K R ≫ dualZeroSection K
  unfold dualZeroSection chartBase
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

variable {K R} {A : Over (Spec (.of K))} [GrpObj A]

/-- Translate a chart by the pullback of an infinitesimal point. -/
def dualTranslate (x : Over.mk (chartBase K R) ⟶ A) (t : dualFieldSource K ⟶ A) :
    dualChartSource K R ⟶ A :=
  (dualChartProj K R ≫ x) * (dualChartScalar K R ≫ t)

theorem dualTranslate_zero (x : Over.mk (chartBase K R) ⟶ A)
    (t : dualFieldSource K ⟶ A) (ht : dualFieldZero K ≫ t = 1) :
    dualChartZero K R ≫ dualTranslate x t = x := by
  have h : dualChartZero K R ≫ dualChartProj K R = 𝟙 _ := by
    apply Over.OverMorphism.ext
    exact dualSection_proj R
  unfold dualTranslate
  rw [MonObj.comp_mul, ← Category.assoc, h, Category.id_comp,
    ← Category.assoc, dualScalar_square, Category.assoc, ht, MonObj.comp_one, mul_one]

end
end Q484.Local
