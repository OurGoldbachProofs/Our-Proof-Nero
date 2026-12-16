import Q484.Curve.SchemeParameter
import Q484.Geometry.LocalAffine
import Q484.Geometry.SmallChart

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra fieldPointTopology VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {F L : Type} [Field F] [NontriviallyNormedField L] [Algebra F L]

theorem scheme_dense (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom]
    (h : ∀ (R : Type) [CommRing R] [Algebra F R] [Algebra.FiniteType F R] (x : R →ₐ[F] L),
      (fun a => x a) ∈ closure (Set.range (fun e : R →ₐ[F] F => fun a => algebraMap F L (e a)))) :
    DenseRange (fun r : fieldSource F ⟶ X => fieldPointArrow F L ≫ r) := by
  intro x
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show x.left (⊥ : PrimeSpectrum L) ∈ (⊤ : X.left.Opens) from trivial)
  letI : Algebra.FiniteType F Γ(X.left,U) := curve_section_finite U hU
  let D := Γ(X.left,U) →ₐ[F] L
  let ev : D → Γ(X.left,U) → L := fun e a => e a
  letI : TopologicalSpace D := TopologicalSpace.induced ev inferInstance
  let p : D → (Over.mk (fieldSpecMap F L) ⟶ X) := fun e =>
    Over.homMk (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ hU.fromSpec) (by
      rw [Category.assoc, sectionAlgebra_fromSpec (A := X) U hU, ← Spec.map_comp]
      unfold fieldSpecMap
      apply congrArg Spec.map
      ext a
      exact e.commutes a)
  have cp : Continuous p := by
    apply continuous_of_local_affine
    intro e
    refine ⟨.of Γ(X.left,U),hU.fromSpec,fun f => f.toRingHom,?_,
      Eventually.of_forall fun _ => rfl⟩
    intro a
    have he : Continuous ev := continuous_induced_dom
    exact ((continuous_apply a).comp he).continuousAt
  have he : p (ambientEval U x hx) = x := by
    apply Over.OverMorphism.ext
    exact ambientEval_fromSpec U x hx hU
  apply mem_closure_iff.mpr
  intro W ho hw
  obtain ⟨V,hV,hpre⟩ := ho.preimage cp
  have hv : ev (ambientEval U x hx) ∈ V := by
    change ambientEval U x hx ∈ ev ⁻¹' V
    rw [hpre]
    exact Set.mem_preimage.mpr (he.symm ▸ hw)
  obtain ⟨_,hv',e,rfl⟩ := mem_closure_iff.mp (h Γ(X.left,U) (ambientEval U x hx)) V hV hv
  let q := Spec.map (CommRingCat.ofHom e.toRingHom) ≫ hU.fromSpec
  have hq : q ≫ X.hom = 𝟙 _ := by
    unfold q
    rw [Category.assoc, sectionAlgebra_fromSpec (A := X) U hU, ← Spec.map_comp,
      ← Spec.map_id]
    apply congrArg Spec.map
    ext a
    exact e.commutes a
  let r : fieldSource F ⟶ X := Over.homMk q hq
  let f : D := (Algebra.ofId F L).comp e
  have hp : fieldPointArrow F L ≫ r = p f := by
    apply Over.OverMorphism.ext
    change fieldSpecMap F L ≫ q = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ hU.fromSpec
    unfold q fieldSpecMap
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  refine ⟨p f,?_,r,hp⟩
  change f ∈ p ⁻¹' W
  rw [← hpre]
  exact hv'

theorem ambient_dense {A : AbelianVariety F} (E : VectorExtension A)
    (h : ∀ (R : Type) [CommRing R] [Algebra F R] [Algebra.FiniteType F R] (x : R →ₐ[F] L),
      (fun a => x a) ∈ closure (Set.range (fun e : R →ₐ[F] F => fun a => algebraMap F L (e a)))) :
    DenseRange (restrictPoints E.total (fieldPointArrow F L)) := by
  exact scheme_dense E.total h

end Q484.Curve
