import Q484.Curve.ModelSimpleCriterion
import Q484.Curve.SigmaEndSpace

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct Matrix
attribute [local instance] fieldPointModule endTensorModule endRatAlgebra

set_option maxHeartbeats 3000000 in
theorem sigmaBaseIntertwine {k F : Type} [Field k] [Field F] [CharZero F] [Algebra k F]
    {D : Type*} [DivisionRing D] [Algebra ℚ D]
    {n d : ℕ} {σ : Type*} [Fintype σ]
    (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom] [IsMonHom iso.inv]
    (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D)
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (a : σ → ℕ) (T : (Fin d → F) ≃ₗ[F] ((Σ j, Fin n × Fin (a j)) → F))
    (ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →ₐ[ℚ] Module.End F (Fin d → F))
    (hT : ∀ (s : σ) (b : Fin (a s)) (f : B.variety ⟶ B.variety) [IsMonHom f],
      (Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩) *
        A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull (fieldEndLift A B iso f)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift A B iso f))) =
      W ((1 : F) ⊗ₜ[ℚ] R (rationalTensor (fieldEndRing B F)
        (fieldEnd B F f))) s * (Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩))
    (deriv : ∀ f : A.variety ⟶ A.variety, ∀ [IsMonHom f],
      ρ (rationalTensor _ (fieldEnd A F f)) =
        Matrix.toLin' (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull f (MonObj.one_comp (X := fieldSource F) f))))
    (inc : (ℚ ⊗[ℤ] fieldEndRing B F) →ₐ[ℚ] (ℚ ⊗[ℤ] fieldEndRing A F))
    (hinc : ∀ (f : B.variety ⟶ B.variety) [IsMonHom f],
      inc (rationalTensor _ (fieldEnd B F f)) = rationalTensor _ (fieldEnd A F (fieldEndLift A B iso f))) :
    ∀ t s x, simpleProjection a T s (ρ (inc (R.symm t)) x) =
      W ((1 : F) ⊗ₜ[ℚ] t) s * simpleProjection a T s x := by
  classical
  intro t s x
  ext i b
  let M := Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩
  have eval (y : Fin d → F) : (fun z => T y ⟨s,z,b⟩) = M *ᵥ y := by
    have hy : y = ∑ k, y k • (Pi.single k 1 : Fin d → F) := by
      funext l
      simp [Finset.sum_apply,Pi.single_apply]
    funext z
    conv_lhs => rw [hy]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.mulVec,dotProduct,M,Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let u : D →+ (Fin n → F) := {
    toFun := fun r => M *ᵥ (ρ (inc (R.symm r)) x)
    map_zero' := by simp
    map_add' := by intros; rw [map_add,map_add,map_add,LinearMap.add_apply,Matrix.mulVec_add] }
  let v : D →+ (Fin n → F) := {
    toFun := fun r => W ((1 : F) ⊗ₜ[ℚ] r) s *ᵥ (M *ᵥ x)
    map_zero' := by simp
    map_add' := by intros; rw [TensorProduct.tmul_add,map_add,Pi.add_apply,Matrix.add_mulVec] }
  have he : u t = v t := by
    refine rationalLogExt R.toRingEquiv.toAddEquiv.toAddMonoidHom R.surjective u v ?_ t
    intro z
    obtain ⟨f,hf,rfl⟩ := fieldEnd_surjective B F z
    let y := rationalTensor (fieldEndRing B F) (fieldEnd B F f)
    change M *ᵥ (ρ (inc (R.symm (R y))) x) = W ((1 : F) ⊗ₜ[ℚ] R y) s *ᵥ (M *ᵥ x)
    unfold y
    rw [R.symm_apply_apply,hinc,deriv,Matrix.toLin'_apply,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    exact congrArg (fun H => H *ᵥ x) (hT s b f)
  change T (ρ (inc (R.symm t)) x) ⟨s,i,b⟩ =
    (W ((1 : F) ⊗ₜ[ℚ] t) s *ᵥ (fun z => T x ⟨s,z,b⟩)) i
  rw [eval x]
  exact (congrFun (eval (ρ (inc (R.symm t)) x)) i).trans (congrFun he i)

set_option maxHeartbeats 3000000 in
theorem sigmaContainsBase {k F : Type} [Field k] [Field F] [CharZero F] [Algebra k F]
    {D : Type*} [DivisionRing D] [Algebra ℚ D]
    {n d : ℕ} {σ : Type*} [Fintype σ] (m : ℕ)
    (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom] [IsMonHom iso.inv]
    (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D)
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (a : σ → ℕ) (T : (Fin d → F) ≃ₗ[F] ((Σ j, Fin n × Fin (a j)) → F))
    (ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →ₐ[ℚ] Module.End F (Fin d → F))
    (hT : ∀ (s : σ) (b : Fin (a s)) (f : B.variety ⟶ B.variety) [IsMonHom f],
      (Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩) *
        A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull (fieldEndLift A B iso f)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift A B iso f))) =
      W ((1 : F) ⊗ₜ[ℚ] R (rationalTensor (fieldEndRing B F)
        (fieldEnd B F f))) s * (Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩))
    (deriv : ∀ f : A.variety ⟶ A.variety, ∀ [IsMonHom f],
      ρ (rationalTensor _ (fieldEnd A F f)) =
        Matrix.toLin' (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull f (MonObj.one_comp (X := fieldSource F) f))))
    (inc : (ℚ ⊗[ℤ] fieldEndRing B F) →ₐ[ℚ] (ℚ ⊗[ℤ] fieldEndRing A F))
    (hinc : ∀ (f : B.variety ⟶ B.variety) [IsMonHom f],
      inc (rationalTensor _ (fieldEnd B F f)) = rationalTensor _ (fieldEnd A F (fieldEndLift A B iso f))) :
    (inc.comp R.symm.toAlgHom).range ≤ sigmaFieldSpace m n a ρ.toRingHom (simpleProjection a T) := by
  classical
  refine sigmaFieldSpace_contains m n a ρ.toRingHom (simpleProjection a T)
    (inc.comp R.symm.toAlgHom) (fun t => W ((1 : F) ⊗ₜ[ℚ] t)) ?_
  exact sigmaBaseIntertwine A B iso C good R W a T ρ hT deriv inc hinc

end Q484.Curve
