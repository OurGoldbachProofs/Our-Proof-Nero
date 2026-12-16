import Q484.Geometry.Statement
import Q484.Geometry.AbelianTopology
import Q484.Geometry.Closure

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout

attribute [local instance] schemePointZariski

variable {K : Type} [Field K] (A : AbelianVariety K)

set_option backward.isDefEq.respectTransparency false in
theorem pointZeroClosed : IsClosed ({0} : Set A.points) := by
  let e : Spec (.of K) ⟶ A.variety.left := A.origin.left
  have he : e ≫ A.variety.hom = 𝟙 _ := Over.w A.origin
  have : IsClosedImmersion (e ≫ A.variety.hom) := by rw [he]; infer_instance
  have : IsClosedImmersion e := IsClosedImmersion.of_comp e A.variety.hom
  have h : ({0} : Set A.points) =
      (fun x : A.points => pointSupport A.variety x.toMul) ⁻¹' Set.range e := by
    ext x
    constructor
    · rintro (rfl : x = 0)
      exact ⟨(⊥ : PrimeSpectrum K), rfl⟩
    · rintro ⟨t, ht⟩
      let g : Spec (.of K) ⟶ A.variety.left := x.toMul.left
      have hg : g ≫ A.variety.hom = 𝟙 _ := Over.w x.toMul
      change e t = g (⊥ : PrimeSpectrum K) at ht
      obtain ⟨p, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := e) _ _ ht.symm
      have : IsDominant (Limits.pullback.fst g e) := by
        constructor
        intro z
        exact subset_closure ⟨p, @Subsingleton.elim (PrimeSpectrum K) _ _ _⟩
      change x = 0
      apply Additive.toMul.injective
      apply Over.OverMorphism.ext
      change g = e
      apply ext_of_isDominant_of_isSeparated A.variety.hom (hg.trans he.symm)
        (Limits.pullback.fst g e)
      have eq := Limits.pullback.condition (f := g) (g := e)
      have hh := congrArg (fun a => a ≫ A.variety.hom) eq
      simp only [Category.assoc, hg, he, Category.comp_id] at hh
      exact eq.trans (congrArg (fun a => a ≫ e) hh.symm)
  rw [h]
  exact (Scheme.Hom.isClosedEmbedding e).isClosed_range.preimage
    (continuous_induced_dom)

/-- Use the geometric base change as A when applying this to geometric points. -/
theorem denseKernel (x : A.points) (hx : A.cyclicDense x)
    (f : A.points →+ A.points) (φ : A.variety ⟶ A.variety)
    (hφ : ∀ y, (f y).toMul = y.toMul ≫ φ)
    (hkill : f x = 0) : f = 0 := by
  have hc : Continuous f := by
    have he : (f : A.points → A.points) =
        fun y => Additive.ofMul (y.toMul ≫ φ) := by
      funext y
      exact congrArg Additive.ofMul (hφ y)
    rw [he]
    exact pointZariski_continuous A.variety A.variety φ
  have hm : Set.MapsTo f (AddSubgroup.zmultiples x : Set A.points) {0} := by
    intro y hy
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    change f (n • x) = 0
    rw [map_zsmul, hkill, smul_zero]
  apply AddMonoidHom.ext
  intro y
  exact mapsTo_closed_extension hc (pointZeroClosed A) hm (hx y)

end Q484.Readout



