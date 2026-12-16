import Q484.Spread.GaloisInvariantPoints
import Q484.Spread.GaloisAction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {X Z : Over (Spec (.of F))}

private theorem actionOver (X : Over (Spec (.of F))) (σ : K ≃ₐ[F] K) :
    (galoisAction X σ).hom ≫ (baseChange K X).hom = (baseChange K X).hom ≫ galoisBase σ :=
  galoisAction_snd X σ

private theorem conjugate (f : baseChange K X ⟶ baseChange K Z) (σ : K ≃ₐ[F] K) :
    ∃ g : baseChange K X ⟶ baseChange K Z,
      g.left ≫ (galoisAction Z σ).hom = (galoisAction X σ).hom ≫ f.left := by
  have h : (galoisAction X σ).hom ≫ f.left ≫ (galoisAction Z σ⁻¹).hom ≫
      (baseChange K Z).hom = (baseChange K X).hom := by
    rw [actionOver, Over.w_assoc, ← Category.assoc, actionOver, Category.assoc,
      ← galoisBase_mul, mul_inv_cancel, galoisBase_one, Category.comp_id]
  refine ⟨Over.homMk ((galoisAction X σ).hom ≫ f.left ≫ (galoisAction Z σ⁻¹).hom)
    (by simpa only [Category.assoc] using h), ?_⟩
  change ((galoisAction X σ).hom ≫ f.left ≫ (galoisAction Z σ).inv) ≫
    (galoisAction Z σ).hom = _
  rw [Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem conjugateAdd [GrpObj X] [GrpObj Z]
    (f g : baseChange K X ⟶ baseChange K Z) (σ : K ≃ₐ[F] K)
    (hg : g.left ≫ (galoisAction Z σ).hom = (galoisAction X σ).hom ≫ f.left)
    (ha : ∀ T (x y : schemePoints (baseChange K X) T),
      (x + y).toMul ≫ f = (Additive.ofMul (x.toMul ≫ f) + Additive.ofMul (y.toMul ≫ f)).toMul)
    (T : Over (Spec (.of K))) (x y : schemePoints (baseChange K X) T) :
    (x + y).toMul ≫ g = (Additive.ofMul (x.toMul ≫ g) + Additive.ofMul (y.toMul ≫ g)).toMul := by
  let V := Over.mk (T.hom ≫ galoisBase σ)
  let a := twistPoint (galoisBase σ) X (galoisAction X σ) (actionOver X σ) T
  let b := twistPoint (galoisBase σ) Z (galoisAction Z σ) (actionOver Z σ) T
  have he (z : schemePoints (baseChange K X) T) :
      b (Additive.ofMul (z.toMul ≫ g)) = Additive.ofMul ((a z).toMul ≫ f) := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change (z.toMul.left ≫ g.left) ≫ (galoisAction Z σ).hom =
      (z.toMul.left ≫ (galoisAction X σ).hom) ≫ f.left
    rw [Category.assoc, hg, Category.assoc]
  have ax : a (x + y) = a x + a y :=
    twistPoint_add _ X _ (actionOver X σ) T (galoisBase_comp σ) (galoisAction_fst X σ) x y
  have bz (u v : schemePoints (baseChange K Z) T) : b (u + v) = b u + b v :=
    twistPoint_add _ Z _ (actionOver Z σ) T (galoisBase_comp σ) (galoisAction_fst Z σ) u v
  apply Additive.ofMul.injective
  apply twistPoint_injective _ Z _ (actionOver Z σ) T
  refine (he (x + y)).trans ?_
  rw [ax, ha V]
  exact (congrArg₂ (· + ·) (he x).symm (he y).symm).trans (bz _ _).symm

variable [Algebra.IsAlgebraic F K] {A : AbelianVariety F}

theorem galoisInvariant (U W : VectorExtension A) (hu : (baseChangeExtension K U).universal)
    (f : (baseChangeExtension K U).total ⟶ (baseChangeExtension K W).total)
    (hf : f ≫ (baseChangeExtension K W).projection = (baseChangeExtension K U).projection)
    (ha : ∀ T (x y : schemePoints (baseChangeExtension K U).total T),
      (x + y).toMul ≫ f = (Additive.ofMul (x.toMul ≫ f) + Additive.ofMul (y.toMul ≫ f)).toMul)
    (σ : K ≃ₐ[F] K) :
    (galoisAction U.total σ).hom ≫ f.left = f.left ≫ (galoisAction W.total σ).hom := by
  obtain ⟨g, hg⟩ := conjugate (X := U.total) (Z := W.total) f σ
  have hp : g ≫ (baseChangeExtension K W).projection = (baseChangeExtension K U).projection := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (galoisAction A.variety σ).hom).mp
    let p := (Over.pullback (fieldSpecMap F K)).map U.projection
    let q := (Over.pullback (fieldSpecMap F K)).map W.projection
    have hw : (galoisAction W.total σ).hom ≫ q.left = q.left ≫ (galoisAction A.variety σ).hom :=
      galoisAction_naturality W.projection σ
    have h : f.left ≫ q.left = p.left := congrArg (fun t => t.left) hf
    change (g.left ≫ q.left) ≫ (galoisAction A.variety σ).hom =
      p.left ≫ (galoisAction A.variety σ).hom
    rw [Category.assoc, ← hw, ← Category.assoc, hg, Category.assoc, h]
    exact galoisAction_naturality U.projection σ
  have eg : g = f := (hu (baseChangeExtension K W)).unique
    ⟨hp, conjugateAdd (X := U.total) (Z := W.total) f g σ hg ha⟩ ⟨hf, ha⟩
  exact hg.symm.trans (congrArg (fun t => t.left ≫ (galoisAction W.total σ).hom) eg)

end
end Q484.Spread
