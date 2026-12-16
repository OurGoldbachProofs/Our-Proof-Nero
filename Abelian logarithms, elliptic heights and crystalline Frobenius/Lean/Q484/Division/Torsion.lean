import Q484.Geometry.Milne
import Q484.Readout.Tower

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Division
open Q484.Geometry Q484.Readout

variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] [IsAlgClosed Ω]

private theorem descend_finite_ring {R : Type} [CommRing R] (a : Ω →+* R)
    (ha : a.Finite) (b : R →+* L) (hb : b.comp a = algebraMap Ω L) :
    ∃ c : R →+* Ω, (algebraMap Ω L).comp c = b := by
  letI := a.toAlgebra
  letI : Module.Finite Ω R := ha
  let g : R →ₐ[Ω] L := { b with commutes' := fun r => DFunLike.congr_fun hb r }
  letI : Module.Finite Ω g.range :=
    Module.Finite.of_surjective g.rangeRestrict.toLinearMap g.rangeRestrict_surjective
  let e := RingEquiv.ofBijective (algebraMap Ω g.range)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toRingHom.comp g.rangeRestrict.toRingHom, RingHom.ext fun x => ?_⟩
  exact congrArg (fun z : g.range => (z : L)) (e.apply_symm_apply (g.rangeRestrict x))

/-- A point over an extension of an algebraically closed field on a finite scheme descends. -/
theorem descend_finite_scheme {X : Scheme.{0}} (f : X ⟶ Spec (.of Ω))
    [IsFinite f] (x : Spec (.of L) ⟶ X) (hx : x ≫ f = fieldSpecMap Ω L) :
    ∃ y : Spec (.of Ω) ⟶ X, fieldSpecMap Ω L ≫ y = x := by
  haveI : IsAffine X := isAffine_of_isAffineHom f
  let a := Spec.preimage (X.isoSpec.inv ≫ f)
  let b := Spec.preimage (x ≫ X.isoSpec.hom)
  have ha : Spec.map a = X.isoSpec.inv ≫ f := Spec.map_preimage _
  have hb : Spec.map b = x ≫ X.isoSpec.hom := Spec.map_preimage _
  have ht : IsFinite (Spec.map a) := by rw [ha]; infer_instance
  have hw : a ≫ b = CommRingCat.ofHom (algebraMap Ω L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ha, hb, Category.assoc, Iso.hom_inv_id_assoc]
    exact hx
  obtain ⟨c, hc⟩ := descend_finite_ring a.hom ((IsFinite.SpecMap_iff a).mp ht) b.hom
    (congrArg CommRingCat.Hom.hom hw)
  have he : CommRingCat.ofHom c ≫ CommRingCat.ofHom (algebraMap Ω L) = b :=
    CommRingCat.hom_ext hc
  refine ⟨Spec.map (CommRingCat.ofHom c) ≫ X.isoSpec.inv, ?_⟩
  unfold fieldSpecMap
  rw [← Category.assoc, ← Spec.map_comp, he, hb, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

variable {K : Type} [Field K] [Algebra K L]

theorem division_point_descends (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra Ω L]
    [IsScalarTower K Ω L] [IsAlgClosed Ω] (A : AbelianVariety K) {N : ℕ}
    (hfin : IsFinite (A.multiplication N).left) (a : A.pointsOver L) (p : A.pointsOver Ω)
    (ha : N • a = towerPoints K Ω L A.variety p) :
    ∃ b : A.pointsOver Ω, towerPoints K Ω L A.variety b = a := by
  have h : a.toMul ≫ A.multiplication N = towerArrow K Ω L ≫ p.toMul := by
    rw [A.multiplication_apply, natCast_zsmul]
    exact congrArg Additive.toMul ha
  have hw : a.toMul.left ≫ (A.multiplication N).left = fieldSpecMap Ω L ≫ p.toMul.left :=
    congrArg (fun z : Over.mk (fieldSpecMap K L) ⟶ A.variety => z.left) h
  obtain ⟨y, hy⟩ := descend_finite_scheme (pullback.snd (A.multiplication N).left p.toMul.left)
    (pullback.lift a.toMul.left (fieldSpecMap Ω L) hw) (pullback.lift_snd _ _ _)
  let q := y ≫ pullback.fst (A.multiplication N).left p.toMul.left
  have hq : fieldSpecMap Ω L ≫ q = a.toMul.left := by
    unfold q
    rw [← Category.assoc, hy, pullback.lift_fst]
  haveI : Epi (fieldSpecMap Ω L) := fieldSpecMap_epi Ω L
  have hq' : q ≫ A.variety.hom = fieldSpecMap K Ω := by
    apply (cancel_epi (fieldSpecMap Ω L)).mp
    rw [← Category.assoc, hq]
    exact (Over.w a.toMul).trans (Over.w (towerArrow K Ω L)).symm
  refine ⟨Additive.ofMul (Over.homMk q hq'), ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact hq

/-- Milne, Abelian Varieties, Theorem 8.2, via the same finite flat input as
`AbelianVariety.milne_surjective_over`. -/
theorem torsion_descends (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra Ω L]
    [IsScalarTower K Ω L] [IsAlgClosed Ω] (A : AbelianVariety K) (hMilne : A.MilneFiniteFlat)
    {N : ℕ} (hN : N ≠ 0) (a : A.pointsOver L) (ha : N • a = 0) :
    ∃ b : A.pointsOver Ω, towerPoints K Ω L A.variety b = a :=
  division_point_descends Ω A (hMilne N (Nat.pos_of_ne_zero hN)).1 a 0
    (ha.trans (map_zero _).symm)

end Q484.Division
