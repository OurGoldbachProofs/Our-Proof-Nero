import Q484.HeightFull.SchemeFibres
import Q484.Geometry.Points

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry

variable {O Ω V : Type} [CommRing O] [Field Ω] [AddCommGroup V]
  (X : Over (Spec (.of O))) [GrpObj X] [IsCommMonObj X]

noncomputable def modelMultiply (N : ℕ) : X ⟶ X :=
  (N • Additive.ofMul (𝟙 X)).toMul

theorem modelMultiply_apply (N : ℕ) {T : Over (Spec (.of O))} (x : schemePoints X T) :
    x.toMul ≫ modelMultiply X N = (N • x).toMul := by
  change (restrictPoints X x.toMul (N • Additive.ofMul (𝟙 X))).toMul = _
  have h : restrictPoints X x.toMul (Additive.ofMul (𝟙 X)) = x :=
    congrArg Additive.ofMul (Category.comp_id x.toMul)
  rw [map_nsmul,h]

noncomputable def sectionEquiv {T : Scheme.{0}} (t : T ⟶ Spec (.of O)) :
    schemePoints X (Over.mk t) ≃ {x : T ⟶ X.left // x ≫ X.hom = t} where
  toFun x := ⟨x.toMul.left,Over.w x.toMul⟩
  invFun x := Additive.ofMul (Over.homMk x.val x.property)
  left_inv x := rfl
  right_inv x := rfl

abbrev integralPoints := schemePoints X (Over.mk (𝟙 (Spec (.of O))))

noncomputable abbrev modelArrow (ρ : O →+* Ω) :
    Over.mk (Spec.map (CommRingCat.ofHom ρ)) ⟶ Over.mk (𝟙 (Spec (.of O))) :=
  Over.homMk _ (Category.comp_id _)

theorem model_etale_fibres (ρ : O →+* Ω) (N : ℕ)
    [IsFinite (modelMultiply X N).left] [Etale (modelMultiply X N).left]
    (k : integralPoints X →+ V)
    (generic : V ≃+ schemePoints X (Over.mk (Spec.map (CommRingCat.ofHom ρ))))
    (base : ∀ u, generic (k u) = restrictPoints X (modelArrow ρ) u) :
    EtaleFibres ρ N k := by
  apply etale_fibres_of_scheme X.hom (modelMultiply X N).left (Over.w _) ρ N k
    (sectionEquiv X (𝟙 _)) (generic.toEquiv.trans (sectionEquiv X _))
  · intro v
    change (generic (N • v)).toMul.left = (generic v).toMul.left ≫ (modelMultiply X N).left
    rw [map_nsmul,← modelMultiply_apply]
    rfl
  · intro u
    change (generic (k u)).toMul.left = _ ≫ u.toMul.left
    rw [base]
    rfl

end Q484.Height

