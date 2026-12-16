import Q484.Curve.FieldEndLog
import Q484.Rank.TensorLog

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct Matrix
attribute [local instance] fieldPointModule endTensorModule
noncomputable section

set_option maxHeartbeats 1800000 in
theorem geometricEndLog {F L : Type} [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra F L] {d : ℕ}
    (A : AbelianVariety F) (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (logfac : A.points →+ (Fin d → L)) (hl : A.normalizedLog p C logfac)
    (ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →+ Module.End F (Fin d → F))
    (deriv : ∀ g : A.variety ⟶ A.variety, ∀ [IsMonHom g],
      ρ (rationalTensor _ (fieldEnd A F g)) =
        Matrix.toLin' (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull g (MonObj.one_comp (X := fieldSource F) g))))
    (r : ℚ ⊗[ℤ] fieldEndRing A F) (x : ℚ ⊗[ℤ] A.points) :
    rationalLift logfac (r • x) =
      (Matrix.toLin'.symm (ρ r)).map (algebraMap F L) *ᵥ rationalLift logfac x := by
  let f : (ℚ ⊗[ℤ] fieldEndRing A F) →+ (Fin d → L) := {
    toFun := fun s => rationalLift logfac (s • x)
    map_zero' := by
      have hz := add_smul (0 : ℚ ⊗[ℤ] fieldEndRing A F) 0 x
      rw [zero_add] at hz
      have he := add_left_cancel ((add_zero _).trans hz)
      rw [← he, map_zero]
    map_add' := by intros; rw [add_smul, map_add] }
  let h : (ℚ ⊗[ℤ] fieldEndRing A F) →+ (Fin d → L) := {
    toFun := fun s => (Matrix.toLin'.symm (ρ s)).map (algebraMap F L) *ᵥ rationalLift logfac x
    map_zero' := by simp
    map_add' := by
      intro s t
      rw [map_add, map_add, Matrix.map_add, Matrix.add_mulVec]
      exact map_add _ }
  refine rationalLogExt (AddMonoidHom.id _) Function.surjective_id f h ?_ r
  intro s
  obtain ⟨g,hg,eg⟩ := s.property
  have es : s = fieldEnd A F g := Subtype.ext (AddMonoidHom.ext eg)
  rw [es]
  let u := rationalTensor (fieldEndRing A F) (fieldEnd A F g)
  let l : (ℚ ⊗[ℤ] A.points) →+ (Fin d → L) := {
    toFun := fun y => rationalLift logfac (u • y)
    map_zero' := by rw [smul_zero, map_zero]
    map_add' := by intros; rw [smul_add, map_add] }
  let t := (Matrix.toLin' ((Matrix.toLin'.symm (ρ u)).map (algebraMap F L))).toAddMonoidHom.comp
    (rationalLift logfac).toAddMonoidHom
  refine rationalLogExt (AddMonoidHom.id _) Function.surjective_id l t ?_ x
  intro b
  change rationalLift logfac (rationalTensor _ (fieldEnd A F g) • rationalTensor A.points b) =
    (Matrix.toLin'.symm (ρ (rationalTensor _ (fieldEnd A F g)))).map (algebraMap F L) *ᵥ
      rationalLift logfac (rationalTensor A.points b)
  rw [← fieldEndActs, rationalLift_apply, rationalLift_apply, deriv, LinearEquiv.symm_apply_apply]
  exact A.normalizedLog_natural A g C good C good p logfac hl logfac hl b

end
end Q484.Curve

