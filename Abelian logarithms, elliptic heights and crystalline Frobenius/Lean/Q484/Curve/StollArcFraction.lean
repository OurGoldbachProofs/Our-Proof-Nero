import Q484.Curve.StollChart
import Q484.Geometry.AffineEval
import Q484.Geometry.SectionExtension

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Filter Topology
attribute [local instance] sectionAlgebra Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {k K : Type} [Field k] [NontriviallyNormedField K] [Algebra k K]
    (C : Over (Spec (.of k))) [IsIntegral C.left] (x : fieldSource k ⟶ C)
    (U : C.left.Opens) (hU : IsAffineOpen U) (hx : pointSupport C x ∈ U)

noncomputable def stollArcGerm : Γ(C.left,U) →ₐ[k] stollStalk C x where
  toRingHom := (C.left.presheaf.germ U (pointSupport C x) hx).hom
  commutes' a := by
    have hh : C.hom.appLE ⊤ U (by simp) ≫ C.left.presheaf.germ U (pointSupport C x) hx =
        C.hom.appTop ≫ C.left.presheaf.germ ⊤ (pointSupport C x) trivial := by
      simp only [Scheme.Hom.appLE,Category.assoc,TopCat.Presheaf.germ_res]
      rfl
    exact congrArg (fun u : Γ(Spec (.of k), ⊤) ⟶ Lie.localRing C x =>
      u ((Scheme.ΓSpecIso (.of k)).inv a)) hh

theorem stollArcGermInjective : Function.Injective (stollArcGerm C x U hx) := by
  letI : Nonempty U := ⟨⟨_,hx⟩⟩
  intro a b he
  apply C.left.germToFunctionField_injective U
  rw [← C.left.algebraMap_germ_eq_germToFunctionField hx a,
    ← C.left.algebraMap_germ_eq_germToFunctionField hx b]
  exact congrArg (algebraMap (stollStalk C x) C.left.functionField) he

include hU in
theorem stollArcFraction (y : K → (Over.mk (fieldSpecMap k K) ⟶ C))
    (hy : ∀ z, (y z).left (⊥ : PrimeSpectrum K) ∈ U)
    (h0 : y 0 = fieldPointArrow k K ≫ x) (s : stollStalk C x) :
    ∃ a b : Γ(C.left,U), s * stollArcGerm C x U hx b = stollArcGerm C x U hx a ∧
      ambientEval U (y 0) (hy 0) b ≠ 0 := by
  let z : U := ⟨pointSupport C x,hx⟩
  letI : Algebra Γ(C.left,U) (stollStalk C x) :=
    TopCat.Presheaf.algebra_section_stalk C.left.presheaf z
  let M := (hU.primeIdealOf z).asIdeal.primeCompl
  letI : IsLocalization M (stollStalk C x) := hU.isLocalization_stalk z
  obtain ⟨⟨a,b⟩,ha⟩ := IsLocalization.surj M s
  refine ⟨a,b,ha,?_⟩
  have hb : IsUnit (C.left.presheaf.germ U (pointSupport C x) hx b.val) :=
    IsLocalization.map_units (stollStalk C x) b
  have hn := (hb.map (Lie.augmentation C x)).ne_zero
  rw [stoll_augmentation_section] at hn
  have he (w : Over.mk (fieldSpecMap k K) ⟶ C) (hw : w.left (⊥ : PrimeSpectrum K) ∈ U)
      (eq : w = fieldPointArrow k K ≫ x) :
      ambientEval U w hw b.val = algebraMap k K (sectionValue U b.val x.left hx) := by
    subst w
    exact sectionValue_fieldSpecMap (K := k) (L := K) U b.val x.left hw hx
  rw [he _ _ h0]
  exact (map_ne_zero_iff _ (algebraMap k K).injective).mpr hn

end Q484.Curve
