import Q484.Curve.FieldEndAction
import Q484.Curve.ModelInclusion
import Q484.Geometry.LogAbelian

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct Matrix
attribute [local instance] fieldPointModule endTensorModule
noncomputable section

theorem rationalLogExt {G V : Type*} [AddCommGroup G] [AddCommGroup V]
    {L : Type} [Field L] [CharZero L] {d : ℕ}
    (e : (ℚ ⊗[ℤ] G) →+ V) (surj : Function.Surjective e)
    (f g : V →+ (Fin d → L))
    (h : ∀ x, f (e (rationalTensor G x)) = g (e (rationalTensor G x))) (x : V) :
    f x = g x := by
  obtain ⟨v,rfl⟩ := surj x
  obtain ⟨m,hm,y,hy⟩ := rationalTensor_denominator v
  have he := h y
  rw [← hy, map_zsmul, map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul L,
    ← Int.cast_smul_eq_zsmul L] at he
  exact smul_right_injective _ (Int.cast_ne_zero.mpr hm : (m : L) ≠ 0) he

variable {k F L : Type} [Field k] [Field F] [CharZero F] [Algebra k F]
  [Algebra.IsAlgebraic ℚ F] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [Algebra F L] {d : ℕ}
  {D M : Type*} [DivisionRing D] [Algebra ℚ D] [AddCommGroup M]
  [Module ℚ M] [Module D M]

def fieldEndLift (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) (g : B.variety ⟶ B.variety) :
    A.variety ⟶ A.variety :=
  iso.hom ≫ (Over.pullback (fieldSpecMap k F)).map g ≫ iso.inv

instance fieldEndLiftMon (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom] [IsMonHom iso.inv]
    (g : B.variety ⟶ B.variety) [IsMonHom g] : IsMonHom (fieldEndLift A B iso g) := by
  let a : ambientBase B.variety F ⟶ ambientBase B.variety F := (Over.pullback (fieldSpecMap k F)).map g
  have : IsMonHom a := (Q484.Spread.baseChange_monHom_iff F g).mpr inferInstance
  change IsMonHom (iso.hom ≫ a ≫ iso.inv)
  infer_instance

set_option maxHeartbeats 2500000 in
theorem fieldEndLog (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom] [IsMonHom iso.inv]
    (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (logfac : A.points →+ (Fin d → L)) (hl : A.normalizedLog p C logfac)
    (rat : (ℚ ⊗[ℤ] B.points) ≃ₗ[ℚ] M)
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D)
    (transport : ∀ (s : ℚ ⊗[ℤ] fieldEndRing B F) (v : ℚ ⊗[ℤ] B.points), rat (s • v) = R s • rat v)
    (localLog : M →+ (Fin d → L))
    (compat : ∀ b, logfac (modelInclusion A B iso b) = localLog (rat (rationalTensor B.points b)))
    (ρ : D →ₗ[ℚ] Matrix (Fin d) (Fin d) F)
    (deriv : ∀ g : B.variety ⟶ B.variety, ∀ [IsMonHom g],
      ρ (R (rationalTensor (fieldEndRing B F) (fieldEnd B F g))) =
        A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull (fieldEndLift A B iso g) (MonObj.one_comp (X := fieldSource F) (fieldEndLift A B iso g))))
    (r : D) (x : M) :
    localLog (r • x) = (ρ r).map (algebraMap F L) *ᵥ localLog x := by
  let f : D →+ (Fin d → L) :=
    { toFun := fun s => localLog (s • x)
      map_zero' := by rw [zero_smul, map_zero]
      map_add' := by intros; rw [add_smul, map_add] }
  let h : D →+ (Fin d → L) :=
    { toFun := fun s => (ρ s).map (algebraMap F L) *ᵥ localLog x
      map_zero' := by
        have hz : (ρ 0).map (algebraMap F L) = 0 := by ext; simp
        rw [hz, Matrix.zero_mulVec]
      map_add' := by
        intro s t
        have ha : (ρ (s+t)).map (algebraMap F L) =
            (ρ s).map (algebraMap F L) + (ρ t).map (algebraMap F L) := by ext; simp
        rw [ha, Matrix.add_mulVec] }
  refine rationalLogExt R.toRingEquiv.toAddEquiv.toAddMonoidHom R.surjective f h ?_ r
  intro s
  obtain ⟨g,hg,eg⟩ := s.property
  have es : s = fieldEnd B F g := by
    apply Subtype.ext
    exact AddMonoidHom.ext eg
  rw [es]
  let u := R (rationalTensor (fieldEndRing B F) (fieldEnd B F g))
  let l : M →+ (Fin d → L) :=
    { toFun := fun y => localLog (u • y)
      map_zero' := by rw [smul_zero, map_zero]
      map_add' := by intros; rw [smul_add, map_add] }
  let t := (Matrix.toLin' ((ρ u).map (algebraMap F L))).toAddMonoidHom.comp localLog
  refine rationalLogExt rat.toLinearMap.toAddMonoidHom rat.surjective l t ?_ x
  intro b
  change localLog (R (rationalTensor (fieldEndRing B F) (fieldEnd B F g)) •
    rat (rationalTensor B.points b)) =
    Matrix.toLin' ((ρ (R (rationalTensor (fieldEndRing B F) (fieldEnd B F g)))).map (algebraMap F L))
      (localLog (rat (rationalTensor B.points b)))
  rw [← transport, ← fieldEndActs, ← compat, ← compat, deriv]
  have sq : fieldEndLift A B iso g ≫ iso.hom = iso.hom ≫ (Over.pullback (fieldSpecMap k F)).map g := by
    rw [fieldEndLift, Category.assoc, Category.assoc, iso.inv_hom_id]
    exact congrArg (fun t => iso.hom ≫ t) (Category.comp_id ((Over.pullback (fieldSpecMap k F)).map g))
  have hn := A.normalizedLog_natural A (fieldEndLift A B iso g) C good C good p logfac hl logfac hl
    (modelInclusion A B iso b)
  rw [modelInclusion_natural A B iso A B iso _ g sq b] at hn
  exact hn

end
end Q484.Curve



