import Q484.Crystal.KahlerAffine
import Q484.Crystal.KahlerSmooth

namespace Q484.Crystal
noncomputable section
open CategoryTheory KaehlerDifferential

universe u
variable (R : Type*) [CommRing R]

def shortH1 {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module R X] [Module R Y] [Module R Z] (d : X →ₗ[R] Y) (e : Y →ₗ[R] Z)
    (h : ∀ x, e (d x) = 0) :
    (ShortComplex.moduleCatMk d e (LinearMap.ext h)).homology ≃ₗ[R]
      (LinearMap.ker e ⧸ cechBoundaries d e h) :=
  (ShortComplex.moduleCatMk d e (LinearMap.ext h)).moduleCatHomologyIso.toLinearEquiv

variable (A : Type u) [CommRing A] [Algebra R A]

local instance wedgeModule : Module R (⋀[A]^2 (KaehlerDifferential R A)) :=
  Module.compHom _ (algebraMap R A)

/-- In relative dimension one, the next arrow is uniquely determined. -/
def curveDeRham [Subsingleton (⋀[A]^2 (KaehlerDifferential R A))] :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.moduleCatMk (D R A).toLinearMap
    (0 : Ω[A⁄R] →ₗ[R] (⋀[A]^2 (KaehlerDifferential R A))) (by rfl)

theorem curveDeRham_rule [Subsingleton (⋀[A]^2 (KaehlerDifferential R A))]
    (x y : A) : (curveDeRham R A).g (x • D R A y) =
      exteriorPower.ιMulti A 2 ![D R A x, D R A y] := by
  change (0 : ⋀[A]^2 (KaehlerDifferential R A)) = _
  exact Subsingleton.elim _ _

def curveForms [Subsingleton (⋀[A]^2 (KaehlerDifferential R A))] :
    (Ω[A⁄R] ⧸ LinearMap.range (D R A).toLinearMap) ≃ₗ[R] (curveDeRham R A).homology :=
  (cechZeroNextEquiv (D R A).toLinearMap (⋀[A]^2 (KaehlerDifferential R A))).trans
    (shortH1 R (D R A).toLinearMap (0 : Ω[A⁄R] →ₗ[R] (⋀[A]^2 (KaehlerDifferential R A)))
      (fun _ => rfl)).symm

variable (B C T : Type u) [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]

def curveCech : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.moduleCatMk (kahlerTotalD R B C T) (kahlerTotalNext R B C T)
    (LinearMap.ext (kahlerTotalSquare R B C T))

def curveCechForms :
    (curveCech R B C T).homology ≃ₗ[R]
    (LinearMap.ker (kahlerTotalNext R B C T) ⧸
      cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)) :=
  shortH1 R _ _ (kahlerTotalSquare R B C T)

variable {A} [Algebra A B] [Algebra A C] [Algebra A T]
  [IsScalarTower R A B] [IsScalarTower R A C] [IsScalarTower R A T]
  [IsScalarTower A B T] [IsScalarTower A C T]
  (a b : A) (hab : IsCoprime a b)
  [IsLocalization.Away a B] [IsLocalization.Away b C]
  [IsLocalization.Away (a*b) T] [IsLocalization.Away (algebraMap A C a) T]

def curveDeRhamComparison [Subsingleton (⋀[A]^2 (KaehlerDifferential R A))] :
    (curveDeRham R A).homology ≃ₗ[R] (curveCech R B C T).homology :=
  (curveForms R A).symm.trans ((kahlerAffineEquiv R B C T a b hab).trans
    (curveCechForms R B C T).symm)

include hab in
theorem weierstrass_comparison_mk (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    {x y : A} (h : (W.map (algebraMap R A)).Equation x y)
    (gen : ∀ z : A, ∃ t ∈ Algebra.adjoin R ({x,y} : Set A),
      IsUnit t ∧ z*t ∈ Algebra.adjoin R ({x,y} : Set A)) (w : Ω[A⁄R]) :
    letI := weierstrass_wedge_zero W h gen
    ∃ z : LinearMap.ker (kahlerTotalNext R B C T),
      z.val = ((KaehlerDifferential.map R R A B w, KaehlerDifferential.map R R A C w), 0) ∧
      curveCechForms R B C T (curveDeRhamComparison R B C T a b hab
        (curveForms R A (Submodule.Quotient.mk w))) = Submodule.Quotient.mk z := by
  letI := weierstrass_wedge_zero W h gen
  obtain ⟨z,hz,he⟩ := kahlerAffineEquiv_mk R B C T a b hab w
  refine ⟨z,hz,?_⟩
  simp only [curveDeRhamComparison, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply, he]

end
end Q484.Crystal
