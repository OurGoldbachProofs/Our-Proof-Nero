import Q484.Curve.FieldEndLog
import Q484.Curve.StackedFactorBaseChange

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct Matrix
attribute [local instance] fieldPointModule endTensorModule
noncomputable section
variable {k F L : Type} [Field k] [Field F] [CharZero F] [Algebra k F]
  [Algebra.IsAlgebraic ℚ F] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [Algebra F L] [Algebra ℚ L] {d n : ℕ}
  {D M : Type*} [DivisionRing D] [Algebra ℚ D] [AddCommGroup M]
  [Module ℚ M] [Module D M]

set_option maxHeartbeats 3000000 in
theorem projectedFieldEndLog (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom] [IsMonHom iso.inv]
    (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (logfac : A.points →+ (Fin d → L)) (hl : A.normalizedLog p C logfac)
    (rat : (ℚ ⊗[ℤ] B.points) ≃ₗ[ℚ] M)
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D)
    (transport : ∀ s v, rat (s • v) = R s • rat v)
    (localLog : M →+ (Fin d → L))
    (compat : ∀ b, logfac (modelInclusion A B iso b) = localLog (rat (rationalTensor B.points b)))
    {σ : Type*} [Fintype σ] (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (s : σ) (T : Matrix (Fin n) (Fin d) F)
    (intertwine : ∀ g : B.variety ⟶ B.variety, ∀ [IsMonHom g],
      T * A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
        (C.pull (fieldEndLift A B iso g) (MonObj.one_comp (X := fieldSource F) (fieldEndLift A B iso g))) =
      W ((1 : F) ⊗ₜ[ℚ] R (rationalTensor (fieldEndRing B F) (fieldEnd B F g))) s * T)
    (r : D) (x : M) :
    T.map (algebraMap F L) *ᵥ localLog (r • x) =
      stackedExtendWedderburn L W ((1 : L) ⊗ₜ[ℚ] r) s *ᵥ (T.map (algebraMap F L) *ᵥ localLog x) := by
  let U := T.map (algebraMap F L)
  let b := (Matrix.toLin' U).toAddMonoidHom.comp localLog
  let u : D →+ (Fin n → L) := {
    toFun := fun t => b (t • x)
    map_zero' := by rw [zero_smul,map_zero]
    map_add' := by intros; rw [add_smul,map_add] }
  let v : D →+ (Fin n → L) := {
    toFun := fun t => stackedExtendWedderburn L W ((1 : L) ⊗ₜ[ℚ] t) s *ᵥ b x
    map_zero' := by simp
    map_add' := by intros; rw [TensorProduct.tmul_add,map_add,Pi.add_apply,Matrix.add_mulVec] }
  refine rationalLogExt R.toRingEquiv.toAddEquiv.toAddMonoidHom R.surjective u v ?_ r
  intro z
  obtain ⟨g,hg,eg⟩ := z.property
  have ez : z = fieldEnd B F g := Subtype.ext (AddMonoidHom.ext eg)
  rw [ez]
  let t := R (rationalTensor (fieldEndRing B F) (fieldEnd B F g))
  let lhs : M →+ (Fin n → L) := {
    toFun := fun y => b (t • y)
    map_zero' := by rw [smul_zero,map_zero]
    map_add' := by intros; rw [smul_add,map_add] }
  let rhs := (Matrix.toLin' (stackedExtendWedderburn L W ((1 : L) ⊗ₜ[ℚ] t) s)).toAddMonoidHom.comp b
  refine rationalLogExt rat.toLinearMap.toAddMonoidHom rat.surjective lhs rhs ?_ x
  intro y
  change U *ᵥ localLog (R (rationalTensor (fieldEndRing B F) (fieldEnd B F g)) •
    rat (rationalTensor B.points y)) =
    stackedExtendWedderburn L W ((1 : L) ⊗ₜ[ℚ] t) s *ᵥ (U *ᵥ localLog (rat (rationalTensor B.points y)))
  rw [← transport, ← fieldEndActs, ← compat, ← compat, stackedExtendWedderburn_one]
  have sq : fieldEndLift A B iso g ≫ iso.hom = iso.hom ≫ (Over.pullback (fieldSpecMap k F)).map g := by
    rw [fieldEndLift, Category.assoc, Category.assoc, iso.inv_hom_id]
    exact congrArg (fun t => iso.hom ≫ t) (Category.comp_id ((Over.pullback (fieldSpecMap k F)).map g))
  have hn := A.normalizedLog_natural A (fieldEndLift A B iso g) C good C good p logfac hl logfac hl
    (modelInclusion A B iso y)
  rw [modelInclusion_natural A B iso A B iso _ g sq y] at hn
  have hi := congrArg (fun H => Matrix.map H (algebraMap F L)) (intertwine g)
  rw [Matrix.map_mul,Matrix.map_mul] at hi
  change logfac (modelInclusion A B iso (geomPointHom B B g y)) =
    ((A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
      (C.pull (fieldEndLift A B iso g) (MonObj.one_comp (X := fieldSource F) (fieldEndLift A B iso g)))).map
        (algebraMap F L)) *ᵥ logfac (modelInclusion A B iso y) at hn
  rw [hn,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  exact congrArg (fun H => H *ᵥ logfac (modelInclusion A B iso y)) hi

end
end Q484.Curve


