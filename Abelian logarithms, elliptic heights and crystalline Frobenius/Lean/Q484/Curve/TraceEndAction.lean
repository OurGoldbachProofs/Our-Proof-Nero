import Q484.Curve.WeilTrace
import Q484.Rank.EndRing

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory
open scoped CategoryTheory.MonObj
noncomputable section

local notation "Ω" => AlgebraicClosure ℚ
local notation "Epts" => WeierstrassCurve.Affine.Point (descentCurve Ω)
variable [DecidableEq Ω] (A : AbelianVariety ℚ)
  (e : A.pointsOver Ω ≃+ geometricTrace Epts)

def traceEndAction : endRing A Ω →+ AddMonoid.End (geometricTrace Epts) where
  toFun f := e.toAddMonoidHom.comp (f.val.comp e.symm.toAddMonoidHom)
  map_zero' := by apply AddMonoidHom.ext; intro x; exact map_zero e
  map_add' f g := by apply AddMonoidHom.ext; intro x; exact map_add e (f.val (e.symm x)) (g.val (e.symm x))

theorem traceEndAction_apply (f : endRing A Ω) (x : geometricTrace Epts) :
    traceEndAction A e f x = e (f.val (e.symm x)) := rfl

theorem traceEndAction_injective : Function.Injective (traceEndAction A e) := by
  intro f g h
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  have he := congrArg (fun z : AddMonoid.End (geometricTrace Epts) => z (e x)) h
  change e (f.val (e.symm (e x))) = e (g.val (e.symm (e x))) at he
  rw [e.symm_apply_apply] at he
  exact e.injective he

theorem traceEndAction_one (x : geometricTrace Epts) :
    traceEndAction A e 1 x = x := e.apply_symm_apply x

theorem traceEndAction_galois
    (he : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (x : A.pointsOver Ω) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom ((e x).val j) =
        (e (σ • x)).val (absoluteFive σ j))
    (f : endRing A Ω) (σ : Ω ≃ₐ[ℚ] Ω) (x : geometricTrace Epts) :
    traceEndAction A e f (traceAction (descentPointMap σ.toRingEquiv.toRingHom)
      (absoluteFive σ).symm x) =
      traceAction (descentPointMap σ.toRingEquiv.toRingHom) (absoluteFive σ).symm
        (traceEndAction A e f x) := by
  have h (y : A.pointsOver Ω) :
      traceAction (descentPointMap σ.toRingEquiv.toRingHom) (absoluteFive σ).symm (e y) =
        e (σ • y) := by
    apply Subtype.ext
    funext j
    change descentPointMap _ ((e y).val ((absoluteFive σ).symm j)) = _
    rw [he, Equiv.apply_symm_apply]
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [h,traceEndAction_apply,traceEndAction_apply,e.symm_apply_apply,e.symm_apply_apply,h]
  obtain ⟨g,_,hg⟩ := f.property
  rw [hg,hg]
  exact congrArg e (congrArg Additive.ofMul (Category.assoc (galoisArrow σ) y.toMul g))

end
end Q484.Curve

