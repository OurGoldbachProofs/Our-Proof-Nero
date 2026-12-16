import Q484.General.TensorOrbit

namespace Q484.General
open Matrix MvPolynomial
variable {κ θ : Type} [Fintype κ] [DecidableEq κ]

theorem tensor_det_reflect (k : ℕ) (A : Matrix κ κ ℤ)
    (h : (tensorMatrix (k+1) A).det ≠ 0) : A.det ≠ 0 := by
  intro ha
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ha
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  let w : (Fin (k+1) → κ) → ℤ := fun x => ∏ j, v (x j)
  have hw : (tensorMatrix (k+1) A).mulVec w = 0 := by
    unfold w
    rw [tensorMatrix_pure, hz]
    ext x
    simp
  have he := congrArg (fun z => (tensorMatrix (k+1) A).adjugate.mulVec z) hw
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_zero] at he
  have hm : (tensorMatrix (k+1) A).det * w (fun _ => i) = 0 := congrFun he _
  refine (mul_ne_zero h ?_) hm
  simpa [w] using pow_ne_zero (k+1) (show v i ≠ 0 from hi)

theorem integral_test_det [Fintype θ] (k : ℕ) (L : Matrix κ κ (MvPolynomial θ ℤ))
    (x : Option θ → ℤ)
    (h : ((tensorMatrix (k+1) (scaledFamily L)).map (eval x)).det ≠ 0) :
    (L.map (eval (fun i => x (some i)))).det ≠ 0 := by
  rw [tensor_integral_eval, Matrix.det_smul] at h
  apply tensor_det_reflect k
  intro hz
  exact h (by rw [hz,mul_zero])

end Q484.General


