import Q484.Crystal.TraceOpenMorphism
import Q484.Crystal.PDLocEquation

namespace Q484.Crystal
open MvPolynomial WeierstrassCurve.Affine

theorem trace_chart_witness {B k : Type*} [CommRing B] [Field k]
    (r : B →+* k) (W : WeierstrassCurve.Affine B) (d : W.CoordinateRing)
    (A : Type*) [CommRing A] [Algebra B A] [Algebra W.CoordinateRing A]
    [IsScalarTower B W.CoordinateRing A] [IsLocalization.Away d A]
    (U : WeierstrassCurve k) [U.IsElliptic] (hu : U = W.map r)
    (H : MvPolynomial Bool B) (hd : d = aeval (traceRingCoords W) H)
    (f : A →+* k) (hf : ∀ z, f (algebraMap B A z) = r z) :
    ∃ t : U.toAffine.Point, t ≠ 0 ∧ eval (affineCoords U.toAffine t) (map r H) ≠ 0 := by
  subst U
  have equation := pdLocEquation W A
  rw [equation_iff] at equation
  have h : (W.map r).Nonsingular (f (pdLocX W A)) (f (pdLocY W A)) := by
    apply equation_iff_nonsingular.mp
    rw [equation_iff]
    simpa only [WeierstrassCurve.map,map_add,map_mul,map_pow,hf] using congrArg f equation
  let g := f.comp (algebraMap W.CoordinateRing A)
  have hg : ∀ z, g (algebraMap B W.CoordinateRing z) = r z := by
    intro z
    rw [← hf z,IsScalarTower.algebraMap_apply B W.CoordinateRing A z]
    rfl
  have coords : g ∘ traceRingCoords W = affineCoords (W.map r) (.some _ _ h) := by
    funext b
    cases b <;> rfl
  have unit : IsUnit (algebraMap W.CoordinateRing A d) :=
    IsLocalization.map_units A (⟨d,1,by simp⟩ : Submonoid.powers d)
  have hn : g d ≠ 0 := (unit.map f).ne_zero
  rw [hd,trace_eval_chart _ r g hg,coords] at hn
  refine ⟨.some _ _ h,Point.some_ne_zero _,?_⟩
  rw [eval_map]
  exact hn

end Q484.Crystal
