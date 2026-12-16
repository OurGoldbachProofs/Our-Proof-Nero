import Q484.Readout.PolynomialAction

namespace Q484.Stopping

open MvPolynomial Q484.Readout
noncomputable section

variable {ι : Type} [DecidableEq ι]

abbrev TensorWord (ι : Type) (k : ℕ) := Fin k → Unit ⊕ ι ⊕ (ι × ι)

def tensorEntryC (k : ℕ) (ij : TensorWord ι k × TensorWord ι k) :
    MvPolynomial ι ℂ :=
  MvPolynomial.map (algebraMap ℚ ℂ) (tensorShearPolynomial k ij.1 ij.2)

def tensorMatrixUnit {J : Type} [DecidableEq J] (ij : J × J) :
    (J → ℂ) →ₗ[ℂ] (J → ℂ) where
  toFun v i := if i = ij.1 then v ij.2 else 0
  map_add' v w := by funext i; by_cases h : i = ij.1 <;> simp [h]
  map_smul' c v := by funext i; by_cases h : i = ij.1 <;> simp [h]

private theorem matrixUnit_sum {J : Type} [DecidableEq J] [Fintype J]
    (A : (J → ℂ) →ₗ[ℂ] (J → ℂ)) (v : J → ℂ) :
    (∑ ij : J × J, LinearMap.toMatrix' A ij.1 ij.2 • tensorMatrixUnit ij v) = A v := by
  funext i
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [← LinearMap.toMatrix'_mulVec A v]
  simp [Finset.sum_apply, tensorMatrixUnit, Matrix.mulVec, dotProduct]

variable [Fintype ι]

def tensorDegree (ι : Type) [DecidableEq ι] [Fintype ι] (k : ℕ) : ℕ :=
  Finset.univ.sup (fun ij : TensorWord ι k × TensorWord ι k =>
    (tensorEntryC k ij).totalDegree)

theorem tensorEntryC_degree (k : ℕ) (ij : TensorWord ι k × TensorWord ι k) :
    (tensorEntryC k ij).totalDegree ≤ tensorDegree ι k :=
  Finset.le_sup (f := fun a : TensorWord ι k × TensorWord ι k =>
    (tensorEntryC k a).totalDegree) (Finset.mem_univ ij)

/-- L1240–1244. The matrix units and the degree bound are independent
of the complex shear parameter and the subspace under consideration. -/
theorem tensorShear_expansion (k : ℕ) (u : ι → ℂ) (v : TensorWord ι k → ℂ) :
    (∑ ij : TensorWord ι k × TensorWord ι k,
      eval u (tensorEntryC k ij) • tensorMatrixUnit ij v) = tensorShear k u v := by
  have he (ij : TensorWord ι k × TensorWord ι k) :
      eval u (tensorEntryC k ij) =
        LinearMap.toMatrix' (tensorShear k u).toLinearMap ij.1 ij.2 := by
    rw [tensorEntryC, ← eval₂_eq_eval_map, ← aeval_def, tensorShearPolynomial_aeval]
  simp only [he]
  exact matrixUnit_sum (tensorShear k u).toLinearMap v

end
end Q484.Stopping
