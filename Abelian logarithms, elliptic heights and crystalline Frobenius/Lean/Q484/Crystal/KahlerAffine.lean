import Q484.Crystal.KahlerTotal

namespace Q484.Crystal
noncomputable section
open KaehlerDifferential

def cechZeroNextEquiv {R X Y : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (d : X →ₗ[R] Y) (Z : Type*) [AddCommGroup Z] [Module R Z] :
    (Y ⧸ LinearMap.range d) ≃ₗ[R]
      (LinearMap.ker (0 : Y →ₗ[R] Z) ⧸ cechBoundaries d 0 (fun _ => rfl)) := by
  let i := (LinearMap.id : Y →ₗ[R] Y).codRestrict (LinearMap.ker (0 : Y →ₗ[R] Z))
    (fun _ => rfl)
  have hi : LinearMap.range d ≤ (cechBoundaries d (0 : Y →ₗ[R] Z)
      (fun _ => rfl)).comap i := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,rfl⟩
  refine LinearEquiv.ofBijective ((LinearMap.range d).mapQ _ i hi) ⟨?_,?_⟩
  · intro x y
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      induction y using Submodule.Quotient.induction_on with
      | _ b =>
        change Submodule.Quotient.mk (p := cechBoundaries d (0 : Y →ₗ[R] Z)
          (fun _ => rfl)) (i a) = Submodule.Quotient.mk (i b) → _
        rw [Submodule.Quotient.eq, Submodule.Quotient.eq]
        rintro ⟨x,hx⟩
        exact ⟨x,congrArg Subtype.val hx⟩
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | _ a => exact ⟨Submodule.Quotient.mk (a : Y),rfl⟩

universe u
variable (R : Type*) [CommRing R] (B C T : Type u)
  [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  {A : Type u} [CommRing A] [Algebra R A]
  [Algebra A B] [Algebra A C] [Algebra A T]
  [IsScalarTower R A B] [IsScalarTower R A C] [IsScalarTower R A T]
  [IsScalarTower A B T] [IsScalarTower A C T]
  (a b : A) (hab : IsCoprime a b)
  [IsLocalization.Away a B] [IsLocalization.Away b C]
  [IsLocalization.Away (a*b) T] [IsLocalization.Away (algebraMap A C a) T]

/-- Comparison from global one-forms modulo exact forms to the two-chart total H¹. -/
def kahlerAffineEquiv :
    (Ω[A⁄R] ⧸ LinearMap.range (D R A).toLinearMap) ≃ₗ[R]
    (LinearMap.ker (kahlerTotalNext R B C T) ⧸
      cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)) :=
  (cechZeroNextEquiv (D R A).toLinearMap Ω[T⁄R]).trans (kahlerTotalH1Equiv R B C T a b hab)

theorem kahlerAffineEquiv_mk (w : Ω[A⁄R]) :
    ∃ z : LinearMap.ker (kahlerTotalNext R B C T),
      z.val = ((KaehlerDifferential.map R R A B w, KaehlerDifferential.map R R A C w), 0) ∧
      kahlerAffineEquiv R B C T a b hab (Submodule.Quotient.mk w) =
        Submodule.Quotient.mk z := by
  refine ⟨⟨((KaehlerDifferential.map R R A B w, KaehlerDifferential.map R R A C w), 0),
    ?_⟩,rfl,rfl⟩
  have sq : ((KaehlerDifferential.map R R B T).restrictScalars A).comp
      (KaehlerDifferential.map R R A B) =
      ((KaehlerDifferential.map R R C T).restrictScalars A).comp
      (KaehlerDifferential.map R R A C) := by
    ext t
    change KaehlerDifferential.map R R B T (KaehlerDifferential.map R R A B (D R A t)) =
      KaehlerDifferential.map R R C T (KaehlerDifferential.map R R A C (D R A t))
    simp only [KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_apply]
  change KaehlerDifferential.map R R B T (KaehlerDifferential.map R R A B w) -
    KaehlerDifferential.map R R C T (KaehlerDifferential.map R R A C w) - D R T 0 = 0
  rw [map_zero, sub_zero]
  exact sub_eq_zero.mpr (LinearMap.congr_fun sq w)

end
end Q484.Crystal
