import Q484.Curve.MixedJacobian

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj Matrix
noncomputable section

variable {F : Type} [Field F] {d n : ℕ} {σ : Type*}

set_option maxHeartbeats 1800000 in
theorem splitLieMatrix (A : AbelianVariety F) (C : A.parameters (Fin d))
    (hc : A.goodParameters C) (a : σ → ℕ)
    (T : lieSpace A.variety A.origin ≃ₗ[F] ((Σ s, Fin n × Fin (a s)) → F))
    (s : σ) (p : Fin (a s)) (f : A.variety ⟶ A.variety) [IsMonHom f]
    (W : Matrix (Fin n) (Fin n) F)
    (h : ∀ x, (fun v => T (factorDifferential A A f x) ⟨s,v,p⟩) =
      W *ᵥ (fun v => T x ⟨s,v,p⟩)) :
    let U := (lieParameterEquiv A C hc).symm.trans T
    let B := Matrix.of fun v k => U (Pi.single k 1) ⟨s,v,p⟩
    B * A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C hc)
      (C.pull f (MonObj.one_comp (X := fieldSource F) f)) = W * B := by
  classical
  intro U B
  let E := lieParameterEquiv A C hc
  have eval (x : Fin d → F) (i : Fin n) :
      U x ⟨s,i,p⟩ = ∑ k, B i k * x k := by
    have hx : x = ∑ k, Pi.single k (x k) := by
      funext l
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    have hs : Pi.single k (x k) = x k • (Pi.single k 1 : Fin d → F) := by
      funext l
      by_cases he : l = k <;> simp [Pi.single_apply,he]
    rw [hs,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
    rfl
  ext i k
  let v := A.trivialExtension.coordinateVector C (A.trivial_goodParameters C hc) k
  have hv : E.symm (Pi.single k 1) = v := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (A.trivialExtension.coordinateVector_spec C (A.trivial_goodParameters C hc) k).symm
  have hcol (l : Fin d) : E (factorDifferential A A f v) l =
      A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C hc)
        (C.pull f (MonObj.one_comp (X := fieldSource F) f)) l k :=
    factorGermEval A A f C v l
  rw [Matrix.mul_apply]
  simp_rw [← hcol]
  rw [← eval]
  change T (E.symm (E (factorDifferential A A f v))) ⟨s,i,p⟩ =
    (W *ᵥ (fun j => T (E.symm (Pi.single k 1)) ⟨s,j,p⟩)) i
  rw [LinearEquiv.symm_apply_apply,hv]
  exact congrFun (h v) i

end
end Q484.Curve
