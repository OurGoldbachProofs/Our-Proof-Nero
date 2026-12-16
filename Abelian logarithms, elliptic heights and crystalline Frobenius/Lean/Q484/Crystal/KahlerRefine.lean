import Q484.Crystal.KahlerDeRham

namespace Q484.Crystal
noncomputable section
open KaehlerDifferential
universe u
variable (R : Type*) [CommRing R]

section
variable (A B : Type u) [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

def formsRestrict : (Ω[A⁄R] ⧸ LinearMap.range (D R A).toLinearMap) →ₗ[R]
    (Ω[B⁄R] ⧸ LinearMap.range (D R B).toLinearMap) :=
  (LinearMap.range (D R A).toLinearMap).mapQ _
    ((KaehlerDifferential.map R R A B).restrictScalars R) (by
      rintro _ ⟨x,rfl⟩
      exact ⟨algebraMap A B x, (KaehlerDifferential.map_D R R A B x).symm⟩)

variable (C T : Type u) [CommRing C] [CommRing T] [Algebra R C] [Algebra R T]
  [Algebra A C] [Algebra A T] [Algebra B T] [Algebra C T]
  [IsScalarTower R A C] [IsScalarTower R A T] [IsScalarTower R B T]
  [IsScalarTower R C T] [IsScalarTower A B T] [IsScalarTower A C T]

theorem forms_square (w : Ω[A⁄R]) :
    KaehlerDifferential.map R R B T (KaehlerDifferential.map R R A B w) =
      KaehlerDifferential.map R R C T (KaehlerDifferential.map R R A C w) := by
  have sq : ((KaehlerDifferential.map R R B T).restrictScalars A).comp
      (KaehlerDifferential.map R R A B) =
      ((KaehlerDifferential.map R R C T).restrictScalars A).comp
      (KaehlerDifferential.map R R A C) := by
    ext t
    change KaehlerDifferential.map R R B T (KaehlerDifferential.map R R A B (D R A t)) =
      KaehlerDifferential.map R R C T (KaehlerDifferential.map R R A C (D R A t))
    simp only [KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_apply]
  exact LinearMap.congr_fun sq w
end

variable (B C T U V S : Type u)
  [CommRing B] [CommRing C] [CommRing T] [CommRing U] [CommRing V] [CommRing S]
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
  [Algebra B U] [Algebra C V] [Algebra T S]
  [IsScalarTower R B U] [IsScalarTower R C V] [IsScalarTower R T S]
  [Algebra B S] [Algebra C S] [IsScalarTower R B S] [IsScalarTower R C S]
  [IsScalarTower B T S] [IsScalarTower C T S] [IsScalarTower B U S] [IsScalarTower C V S]

def refineOne : ((Ω[B⁄R] × Ω[C⁄R]) × T) →ₗ[R] ((Ω[U⁄R] × Ω[V⁄R]) × S) :=
  (((KaehlerDifferential.map R R B U).restrictScalars R).prodMap
    ((KaehlerDifferential.map R R C V).restrictScalars R)).prodMap
      (IsScalarTower.toAlgHom R T S).toLinearMap

def refineCycles : LinearMap.ker (kahlerTotalNext R B C T) →ₗ[R]
    LinearMap.ker (kahlerTotalNext R U V S) :=
  ((refineOne R B C T U V S).comp (LinearMap.ker (kahlerTotalNext R B C T)).subtype).codRestrict
    _ (by
      rintro ⟨⟨⟨x,y⟩,z⟩,h⟩
      change KaehlerDifferential.map R R B T x - KaehlerDifferential.map R R C T y -
        D R T z = 0 at h
      change KaehlerDifferential.map R R U S (KaehlerDifferential.map R R B U x) -
        KaehlerDifferential.map R R V S (KaehlerDifferential.map R R C V y) -
        D R S (algebraMap T S z) = 0
      have he := congrArg (KaehlerDifferential.map R R T S) h
      rw [map_sub, map_sub, KaehlerDifferential.map_D, map_zero,
        forms_square R B T U S, forms_square R C T V S] at he
      exact he)

def refineClasses :
    (LinearMap.ker (kahlerTotalNext R B C T) ⧸
      cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)) →ₗ[R]
    (LinearMap.ker (kahlerTotalNext R U V S) ⧸
      cechBoundaries (kahlerTotalD R U V S) _ (kahlerTotalSquare R U V S)) :=
  (cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)).mapQ _
    (refineCycles R B C T U V S) (by
      rintro _ ⟨⟨x,y⟩,rfl⟩
      refine ⟨(algebraMap B U x,algebraMap C V y),Subtype.ext ?_⟩
      change ((D R U (algebraMap B U x),D R V (algebraMap C V y)),
          algebraMap U S (algebraMap B U x) - algebraMap V S (algebraMap C V y)) =
        ((KaehlerDifferential.map R R B U (D R B x),KaehlerDifferential.map R R C V (D R C y)),
          algebraMap T S (algebraMap B T x - algebraMap C T y))
      simp only [KaehlerDifferential.map_D, map_sub, ← IsScalarTower.algebraMap_apply])

variable {A E : Type u} [CommRing A] [CommRing E] [Algebra R A] [Algebra R E]
  [Algebra A B] [Algebra A C] [Algebra A T] [Algebra E U] [Algebra E V] [Algebra E S]
  [IsScalarTower R A B] [IsScalarTower R A C] [IsScalarTower R A T]
  [IsScalarTower A B T] [IsScalarTower A C T]
  [IsScalarTower R E U] [IsScalarTower R E V] [IsScalarTower R E S]
  [IsScalarTower E U S] [IsScalarTower E V S]
  [Algebra A E] [Algebra A U] [Algebra A V] [IsScalarTower R A E]
  [IsScalarTower R A U] [IsScalarTower R A V] [IsScalarTower A B U]
  [IsScalarTower A C V] [IsScalarTower A E U] [IsScalarTower A E V]
  (a b : A) (hab : IsCoprime a b) (p q : E) (hpq : IsCoprime p q)
  [IsLocalization.Away a B] [IsLocalization.Away b C]
  [IsLocalization.Away (a*b) T] [IsLocalization.Away (algebraMap A C a) T]
  [IsLocalization.Away p U] [IsLocalization.Away q V]
  [IsLocalization.Away (p*q) S] [IsLocalization.Away (algebraMap E V p) S]

theorem kahler_refinement_natural (x : Ω[A⁄R] ⧸ LinearMap.range (D R A).toLinearMap) :
    refineClasses R B C T U V S (kahlerAffineEquiv R B C T a b hab x) =
      kahlerAffineEquiv R U V S p q hpq (formsRestrict R A E x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ w =>
    obtain ⟨z,hz,he⟩ := kahlerAffineEquiv_mk R B C T a b hab w
    obtain ⟨z',hz',he'⟩ := kahlerAffineEquiv_mk R U V S p q hpq
      (KaehlerDifferential.map R R A E w)
    rw [he]
    change Submodule.Quotient.mk (refineCycles R B C T U V S z) =
      kahlerAffineEquiv R U V S p q hpq (Submodule.Quotient.mk (KaehlerDifferential.map R R A E w))
    rw [he']
    suffices refineCycles R B C T U V S z = z' by rw [this]
    apply Subtype.ext
    change refineOne R B C T U V S z.val = z'.val
    rw [hz,hz']
    change ((KaehlerDifferential.map R R B U (KaehlerDifferential.map R R A B w),
      KaehlerDifferential.map R R C V (KaehlerDifferential.map R R A C w)),algebraMap T S 0) = _
    rw [forms_square R A B E U,forms_square R A C E V,map_zero]

def curveRefine :
    (curveCech R B C T).homology →ₗ[R] (curveCech R U V S).homology :=
  (curveCechForms R U V S).symm.toLinearMap.comp
    ((refineClasses R B C T U V S).comp (curveCechForms R B C T).toLinearMap)

variable [Subsingleton (⋀[A]^2 (KaehlerDifferential R A))]
    [Subsingleton (⋀[E]^2 (KaehlerDifferential R E))]

def curveRestrict :
    (curveDeRham R A).homology →ₗ[R] (curveDeRham R E).homology :=
  (curveForms R E).toLinearMap.comp ((formsRestrict R A E).comp (curveForms R A).symm.toLinearMap)

theorem curve_refinement_natural (x : (curveDeRham R A).homology) :
    curveRefine R B C T U V S (curveDeRhamComparison R B C T a b hab x) =
      curveDeRhamComparison R U V S p q hpq (curveRestrict R (A := A) (E := E) x) := by
  simp only [curveRefine, curveRestrict, curveDeRhamComparison, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply]
  rw [kahler_refinement_natural R B C T U V S a b hab p q hpq]

end
end Q484.Crystal
