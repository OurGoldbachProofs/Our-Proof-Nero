import Q484.Curve.FieldLieSplit

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct Matrix
noncomputable section
variable {k F : Type} [Field k] [Field F] [CharZero F] [Algebra k F]
  {D : Type*} [DivisionRing D] [Algebra ℚ D]
  {n d : ℕ} {σ : Type*} [Fintype σ]

set_option maxHeartbeats 1800000 in
private theorem recoverLieBlock (A : AbelianVariety F) (C : A.parameters (Fin d))
    (hc : A.goodParameters C) (a : σ → ℕ)
    (T : (Fin d → F) ≃ₗ[F] ((Σ s, Fin n × Fin (a s)) → F))
    (s : σ) (p : Fin (a s)) (f : A.variety ⟶ A.variety) [IsMonHom f]
    (W : Matrix (Fin n) (Fin n) F)
    (h : (Matrix.of fun v k => T (Pi.single k 1) ⟨s,v,p⟩) *
        A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C hc)
          (C.pull f (MonObj.one_comp (X := fieldSource F) f)) =
        W * (Matrix.of fun v k => T (Pi.single k 1) ⟨s,v,p⟩))
    (x : lieSpace A.variety A.origin) :
    let U := (lieParameterEquiv A C hc).trans T
    (fun v => U (factorDifferential A A f x) ⟨s,v,p⟩) =
      W *ᵥ (fun v => U x ⟨s,v,p⟩) := by
  classical
  let E := lieParameterEquiv A C hc
  let P : (Fin d → F) →ₗ[F] (Fin n → F) :=
    LinearMap.pi fun i => (LinearMap.proj ⟨s,i,p⟩).comp T.toLinearMap
  let B := Matrix.of fun v k => T (Pi.single k 1) ⟨s,v,p⟩
  have eval (y : Fin d → F) (i : Fin n) : P y i = ∑ k, B i k * y k := by
    have hy : y = ∑ k, Pi.single k (y k) := by
      funext l
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    have hs : Pi.single k (y k) = y k • (Pi.single k 1 : Fin d → F) := by
      funext l
      by_cases he : l = k <;> simp [Pi.single_apply,he]
    rw [hs,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
    rfl
  have eq : P.comp (E.toLinearMap.comp ((factorDifferential A A f).comp E.symm.toLinearMap)) =
      W.mulVecLin.comp P := by
    apply (Pi.basisFun F (Fin d)).ext
    intro k
    rw [Pi.basisFun_apply]
    funext i
    let v := A.trivialExtension.coordinateVector C (A.trivial_goodParameters C hc) k
    have hv : E.symm (Pi.single k 1) = v := by
      apply E.injective
      rw [LinearEquiv.apply_symm_apply]
      exact (A.trivialExtension.coordinateVector_spec C (A.trivial_goodParameters C hc) k).symm
    have hcol (l : Fin d) : E (factorDifferential A A f v) l =
        A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C hc)
          (C.pull f (MonObj.one_comp (X := fieldSource F) f)) l k :=
      factorGermEval A A f C v l
    change P (E (factorDifferential A A f (E.symm (Pi.single k 1)))) i = _
    rw [hv,eval]
    simp_rw [hcol]
    exact congrArg (fun M : Matrix (Fin n) (Fin d) F => M i k) h
  have hx := DFunLike.congr_fun eq (E x)
  change P (E (factorDifferential A A f (E.symm (E x)))) = _ at hx
  rw [LinearEquiv.symm_apply_apply] at hx
  exact hx

set_option maxHeartbeats 3000000 in
theorem integralLieIntertwine (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom] [IsMonHom iso.inv]
    (C : A.parameters (Fin d)) (hc : A.goodParameters C)
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D)
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (a : σ → ℕ) (T : (Fin d → F) ≃ₗ[F] ((Σ j, Fin n × Fin (a j)) → F))
    (hT : ∀ (j : σ) (b : Fin (a j)) (g : B.variety ⟶ B.variety) [IsMonHom g],
      (Matrix.of fun v k => T (Pi.single k 1) ⟨j,v,b⟩) *
        A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C hc)
          (C.pull (fieldEndLift A B iso g)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift A B iso g))) =
      W ((1 : F) ⊗ₜ[ℚ] R (rationalTensor (fieldEndRing B F) (fieldEnd B F g))) j *
        (Matrix.of fun v k => T (Pi.single k 1) ⟨j,v,b⟩))
    (r : fieldEndRing B F →+* Module.End F (lieSpace A.variety A.origin))
    (hr : ∀ g : B.variety ⟶ B.variety, ∀ [IsMonHom g],
      r (fieldEnd B F g) = factorDifferential A A (fieldEndLift A B iso g)) :
    let e := Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) R.symm
    let ρ := (fieldDifferential r).comp e.toAlgHom
    let U := (lieParameterEquiv A C hc).trans T
    ∀ (s : fieldEndRing B F) (j : σ) (b : Fin (a j)) (x : lieSpace A.variety A.origin),
      (fun v => U (ρ ((1 : F) ⊗ₜ[ℚ] R (rationalTensor (fieldEndRing B F) s)) x) ⟨j,v,b⟩) =
      W ((1 : F) ⊗ₜ[ℚ] R (rationalTensor (fieldEndRing B F) s)) j *ᵥ (fun v => U x ⟨j,v,b⟩) := by
  intro e ρ U s j b x
  obtain ⟨g,hg,rfl⟩ := fieldEnd_surjective B F s
  let z := rationalTensor (fieldEndRing B F) (fieldEnd B F g)
  have he : ρ ((1 : F) ⊗ₜ[ℚ] R z) = factorDifferential A A (fieldEndLift A B iso g) := by
    change fieldDifferential r ((1 : F) ⊗ₜ[ℚ] R.symm (R z)) = _
    rw [R.symm_apply_apply]
    exact (fieldDifferential_apply r (fieldEnd B F g)).trans (hr g)
  rw [he]
  exact recoverLieBlock A C hc a T j b (fieldEndLift A B iso g) _ (hT j b g) x

end
end Q484.Curve
