import Q473Plus.Elliptic.GeometricSimple
import Q473Plus.Elliptic.PlaneScalar
import Q473.DepthBridge.NaturalChange
import Q473.DepthBridge.GeometricDimension
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Division
variable {K : Type} [Field K] [NumberField K]

theorem scalar_geometric_simple (analytic : GeometricUniformisation)
    (poincare : PoincareDecomposition) (A : AbelianVariety K) (hd : 0 < A.dim)
    (e : ↥(geometricEndRing A) ≃+* ℤ) :
    ∃ P : PullbackModel A (geometricSpec K).hom, P.variety.dim = A.dim ∧
      SimpleOverClosure P.variety := by
  obtain ⟨P,hP⟩ := exists_geometric_pullback A
  refine ⟨P,hP,Elliptic.simple_of_integer_ends analytic poincare _ (hP.symm ▸ hd) ?_⟩
  let i := (naturalGeometricRingEquiv P).trans e
  intro g
  let r := groundMapEquivNatural P.variety g
  refine ⟨i r,?_⟩
  have h : r = i r • (1 : P.variety.NaturalEnd) := by
    apply i.injective
    rw [map_zsmul,map_one,zsmul_eq_mul,Int.cast_id,mul_one]
  intro x
  exact congrArg (fun u : P.variety.NaturalEnd => u.val (CMBasePoint (AlgebraicClosure K)) x) h

theorem scalar_change_quotient (analytic : GeometricUniformisation)
    (A : AbelianVariety K) (e : ↥(geometricEndRing A) ≃+* ℤ)
    (E : IntermediateField K (AlgebraicClosure K)) [NumberField ↥E]
    (P : PullbackModel A (baseSpecMap E)) (B : AbelianVariety ↥E)
    (hd : 0 < B.dim) (f : GroundMap P.variety B) (u : GroundMap B P.variety)
    (p : ℕ) (hp : 0 < p) (sur : Function.Surjective f.pts)
    (fu : ∀ y, f.pts (u.pts y) = p • y) : Nonempty (↥(geometricEndRing B) ≃+* ℤ) := by
  let i := (geometricChangeEquiv P (closureIso E)).trans e
  apply Elliptic.integer_iso analytic B hd
  apply Elliptic.quotient_integer_ends analytic hd f u p hp sur fu
  intro r
  exact ⟨i r,i.injective (by rw [map_intCast,Int.cast_id])⟩
end Q473Plus
