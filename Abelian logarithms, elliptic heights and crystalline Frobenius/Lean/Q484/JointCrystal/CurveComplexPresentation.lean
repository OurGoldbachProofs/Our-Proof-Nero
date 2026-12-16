import Q484.JointCrystal.CurveComplexAnalytic

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine Q484.Geometry
noncomputable section

structure CurvePresentation {K : Type} [Field K] (W : WeierstrassCurve.Affine K)
    (L : Type) [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ] [Algebra K ℂ] where
  A : AbelianVariety K
  b : A.pointsOver L ≃+ Point (W.baseChange L)
  c : A.pointsOver ℂ ≃+ Point ((W.baseChange L).baseChange ℂ)
  exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)
  Λ : ℤ × ℤ →+ ℂ
  hexp : Function.Surjective exp
  hinj : Function.Injective Λ
  exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v

namespace CurvePresentation
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [Algebra K ℂ] [IsScalarTower K L ℂ] [IsAlgClosed L]
    {W : WeierstrassCurve.Affine K} (d : CurvePresentation W L)

def betti : CurveBetti W L :=
  curveAnalyticBetti W d.A d.b d.c d.exp d.Λ d.hexp d.hinj d.exactness

include d in
theorem div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : Point (W.baseChange L) => m • a) :=
  fun m hm => curveComplexDivision _ (curveComplexMap_injective W d.A d.b d.c) m
    (curveComplexAnalyticDescends W d.A d.b d.c d.exp d.Λ d.hexp d.hinj d.exactness m hm.ne')
    hm.ne' d.exp d.hexp

variable {I : Type} [DecidableEq K] (P : I → W.Point)

def tower : Nat.Primes → ℕ → I → Point (W.baseChange L) :=
  (curveAnalyticTower W d.A d.b d.c d.exp d.Λ d.hexp d.hinj d.exactness P).choose

theorem start : ∀ (l : Nat.Primes) i, l.val • d.tower P l 0 i = weierstrassBasePoint W L (P i) :=
  (curveAnalyticTower W d.A d.b d.c d.exp d.Λ d.hexp d.hinj d.exactness P).choose_spec.1

theorem step : ∀ (l : Nat.Primes) n i, l.val • d.tower P l (n+1) i = d.tower P l n i :=
  (curveAnalyticTower W d.A d.b d.c d.exp d.Λ d.hexp d.hinj d.exactness P).choose_spec.2.1

end CurvePresentation
end
end Q484.JointCrystal


