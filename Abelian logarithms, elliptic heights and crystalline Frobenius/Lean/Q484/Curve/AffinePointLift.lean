import Q484.Geometry.SmallChart
import Q484.Geometry.AffineEval

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
attribute [local instance] sectionAlgebra
variable {k L : Type} [Field k] [Field L] [Algebra k L]
  {A : AbelianVariety k} {E : VectorExtension A} {d : ℕ}

theorem affine_point_commutes (C : E.parameters (Fin d)) (x : E.ambientPoints L)
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (a : k) :
    sectionValue C.U (algebraMap k Γ(E.total.left, C.U) a) x.toMul.left hx =
      algebraMap k L a :=
  (ambientEval C.U x.toMul hx).commutes a

theorem affine_point_lift (C : E.parameters (Fin d)) (hu : IsAffineOpen C.U)
    (x : E.ambientPoints L) (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
    (h : ∀ t : Γ(E.total.left, C.U),
      sectionValue C.U t x.toMul.left hx ∈ Set.range (algebraMap k L)) :
    ∃ y : E.points, restrictPoints E.total (fieldPointArrow k L) y = x := by
  classical
  let g := ambientEval C.U x.toMul hx
  have hr (t) : ∃ b : k, algebraMap k L b = g t := h t
  choose v hv using hr
  have hi := (algebraMap k L).injective
  let f : Γ(E.total.left, C.U) →ₐ[k] k :=
    { toFun := v
      map_one' := hi (by rw [hv, map_one, map_one])
      map_zero' := hi (by rw [hv, map_zero, map_zero])
      map_mul' := fun a b => hi (by rw [hv, map_mul, map_mul, hv, hv])
      map_add' := fun a b => hi (by rw [hv, map_add, map_add, hv, hv])
      commutes' := fun a => hi ((hv _).trans (g.commutes a)) }
  let y : fieldSource k ⟶ E.total :=
    Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ hu.fromSpec) (by
      change (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ hu.fromSpec) ≫ E.total.hom =
        𝟙 (Spec (.of k))
      rw [Category.assoc, sectionAlgebra_fromSpec (A := E.total) C.U hu,
        ← Spec.map_comp, ← Spec.map_id]
      apply congrArg Spec.map
      ext b
      exact f.commutes b)
  refine ⟨Additive.ofMul y, ?_⟩
  change Additive.ofMul (fieldPointArrow k L ≫ y) = Additive.ofMul x.toMul
  apply congrArg Additive.ofMul
  apply Over.OverMorphism.ext
  change fieldSpecMap k L ≫ Spec.map (CommRingCat.ofHom f.toRingHom) ≫ hu.fromSpec =
    x.toMul.left
  unfold fieldSpecMap
  rw [← Category.assoc, ← Spec.map_comp, ← ambientEval_fromSpec C.U x.toMul hx hu]
  apply congrArg (fun z => Spec.map z ≫ hu.fromSpec)
  ext t
  exact hv t

end Q484.Curve
