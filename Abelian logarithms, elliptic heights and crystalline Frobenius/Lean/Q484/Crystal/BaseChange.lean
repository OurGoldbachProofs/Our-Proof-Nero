import Mathlib

namespace Q484.Crystal

open LinearMap

noncomputable section

variable {R U V W H : Type*} [CommRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup H] [Module R H]

/-- A degree-one splitting of a three-term cochain complex. -/
structure SplitMiddle (d : U →ₗ[R] V) (e : V →ₗ[R] W)
    (i : H →ₗ[R] V) (p : V →ₗ[R] H) (s : V →ₗ[R] U) (t : W →ₗ[R] V) : Prop where
  complex : e.comp d = 0
  cycle : e.comp i = 0
  boundary : p.comp d = 0
  section_eq : p.comp i = LinearMap.id
  homotopy : d.comp s + i.comp p + t.comp e = LinearMap.id

namespace SplitMiddle

variable {d : U →ₗ[R] V} {e : V →ₗ[R] W} {i : H →ₗ[R] V} {p : V →ₗ[R] H}
  {s : V →ₗ[R] U} {t : W →ₗ[R] V}

def boundaries (hc : e.comp d = 0) : U →ₗ[R] LinearMap.ker e :=
  d.codRestrict _ (fun x => LinearMap.mem_ker.mpr (DFunLike.congr_fun hc x))

theorem exact_projection (h : SplitMiddle d e i p s t) :
    LinearMap.range (boundaries h.complex) = LinearMap.ker (p.comp (LinearMap.ker e).subtype) := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun h.boundary u)
  · intro hx
    have hp : p x.val = 0 := LinearMap.mem_ker.mp hx
    have he : e x.val = 0 := x.property
    refine ⟨s x.val, Subtype.ext ?_⟩
    change d (s x.val) = x.val
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, hp, he, map_zero, add_zero,
      LinearMap.id_apply] using DFunLike.congr_fun h.homotopy x.val

theorem projection_surj (h : SplitMiddle d e i p s t) :
    Function.Surjective (p.comp (LinearMap.ker e).subtype) := by
  intro y
  exact ⟨⟨i y, LinearMap.mem_ker.mpr (DFunLike.congr_fun h.cycle y)⟩,
    DFunLike.congr_fun h.section_eq y⟩

def cohomology (h : SplitMiddle d e i p s t) :
    ((LinearMap.ker e) ⧸ LinearMap.range (boundaries h.complex)) ≃ₗ[R] H :=
  (Submodule.quotEquivOfEq _ _ h.exact_projection).trans
    ((p.comp (LinearMap.ker e).subtype).quotKerEquivOfSurjective h.projection_surj)

variable (S : Type*) [CommRing S] [Algebra R S]

/-- §7, line 2665. A chosen contraction survives arbitrary scalar extension. -/
theorem change (h : SplitMiddle d e i p s t) :
    SplitMiddle (d.baseChange S) (e.baseChange S) (i.baseChange S)
      (p.baseChange S) (s.baseChange S) (t.baseChange S) := by
  constructor
  · rw [← LinearMap.baseChange_comp, h.complex, LinearMap.baseChange_zero]
  · rw [← LinearMap.baseChange_comp, h.cycle, LinearMap.baseChange_zero]
  · rw [← LinearMap.baseChange_comp, h.boundary, LinearMap.baseChange_zero]
  · rw [← LinearMap.baseChange_comp, h.section_eq, LinearMap.baseChange_id]
  · rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_add, ← LinearMap.baseChange_add, h.homotopy, LinearMap.baseChange_id]

open scoped TensorProduct

abbrev H1 (hc : e.comp d = 0) := (LinearMap.ker e) ⧸ LinearMap.range (boundaries hc)

def comparison (h : SplitMiddle d e i p s t) :
    (S ⊗[R] H1 h.complex) ≃ₗ[S] H1 (h.change S).complex :=
  (LinearEquiv.baseChange R S _ _ h.cohomology).trans (h.change S).cohomology.symm

theorem cohomology_mk (h : SplitMiddle d e i p s t) (x : LinearMap.ker e) :
    h.cohomology (Submodule.Quotient.mk x) = p x.val := rfl

theorem comparison_mk (h : SplitMiddle d e i p s t) (a : S) (x : LinearMap.ker e) :
    comparison S h (a ⊗ₜ[R] (Submodule.Quotient.mk x : H1 h.complex)) =
      Submodule.Quotient.mk (⟨a ⊗ₜ[R] x.val, by
        rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, show e x.val = 0 from x.property,
          TensorProduct.tmul_zero]⟩ : LinearMap.ker (e.baseChange S)) := by
  apply (h.change S).cohomology.injective
  rw [comparison, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    cohomology_mk]
  change (h.cohomology.toLinearMap.baseChange S) (a ⊗ₜ[R] _) =
    p.baseChange S (a ⊗ₜ[R] x.val)
  rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  rfl

end SplitMiddle
end
end Q484.Crystal
