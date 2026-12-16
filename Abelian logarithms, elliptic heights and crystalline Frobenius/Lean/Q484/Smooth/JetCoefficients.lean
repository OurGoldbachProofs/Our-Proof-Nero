import Q484.Smooth.PhaseAction

noncomputable section
namespace Q484.Smooth
open Q484.Compression MvPolynomial

variable {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    (full : Finset σ) (m J : ℕ)

private theorem retained_mul_entry (P : MvPolynomial σ ℂ) (a b : RetainedBox full m J) :
    retainedMatrix full m J (polyMul P) a b =
      (P * monomial b.val.val 1).coeff a.val.val := rfl

set_option maxHeartbeats 900000 in
theorem retained_phaseLinear_sum (c : α → ℂ) (v : α → σ → ℂ) :
    (∑ i, c i • retainedMatrix full m J (polyMul (phaseLinear (v i)))) =
      retainedMatrix full m J (polyMul (phaseLinear (∑ i, c i • v i))) := by
  have he : phaseLinear (∑ i, c i • v i) = ∑ i, C (c i) * phaseLinear (v i) := by
    simp only [phaseLinear, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [he]
  ext a b : 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, retained_mul_entry,
    Finset.sum_mul, coeff_sum, mul_assoc, coeff_C_mul]

variable {K : Type*} [Field K]

def retainedPhaseK (v : σ → K) :
    Matrix (RetainedBox full m J) (RetainedBox full m J) K :=
  Matrix.of fun a b =>
    ((∑ i, C (v i) * X i) * monomial b.val.val 1).coeff a.val.val

theorem retainedPhaseK_map (τ : K →+* ℂ) (v : σ → K) :
    (retainedPhaseK full m J v).map τ =
      retainedMatrix full m J (polyMul (phaseLinear (fun j => τ (v j)))) := by
  ext a b : 1
  change τ (((∑ i, C (v i) * X i) * monomial b.val.val 1).coeff a.val.val) =
    (phaseLinear (fun j => τ (v j)) * monomial b.val.val 1).coeff a.val.val
  rw [← MvPolynomial.coeff_map]
  simp [phaseLinear]

theorem retainedPhaseK_map_sum (τ : K →+* ℂ) (c : α → ℂ) (v : α → σ → K) :
    (∑ i, c i • (retainedPhaseK full m J (v i)).map τ) =
      retainedMatrix full m J (polyMul (phaseLinear
        (∑ i, c i • (fun j => τ (v i j))))) := by
  simp only [retainedPhaseK_map]
  exact retained_phaseLinear_sum full m J c (fun i j => τ (v i j))

end Q484.Smooth
