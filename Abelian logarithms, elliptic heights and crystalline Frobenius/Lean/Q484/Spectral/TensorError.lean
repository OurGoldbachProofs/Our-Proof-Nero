import Q484.Spectral.GramNorm

namespace Q484.Spectral
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def arraySq (A : ι → ℂ) : ℝ := ∑ i, ‖A i‖ ^ 2
def arrayNorm (A : ι → ℂ) : ℝ := Real.sqrt (arraySq A)
def arrayTensor (A : ι → ℂ) (B : κ → ℂ) (p : ι × κ) : ℂ := A p.1 * B p.2
def arrayPower (A : ι → ℂ) (n : ℕ) (x : Fin n → ι) : ℂ := ∏ i, A (x i)

theorem arraySq_matrix (A : Matrix ι κ ℂ) :
    arraySq (fun p : κ × ι => A p.2 p.1) = frobeniusSq A := by
  simp [arraySq, Fintype.sum_prod_type, frobeniusSq]

theorem arraySq_nonneg (A : ι → ℂ) : 0 ≤ arraySq A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem arrayNorm_nonneg (A : ι → ℂ) : 0 ≤ arrayNorm A := Real.sqrt_nonneg _

theorem arrayNorm_sq (A : ι → ℂ) : arrayNorm A ^ 2 = arraySq A :=
  Real.sq_sqrt (arraySq_nonneg A)

theorem arrayNorm_comp_equiv (e : ι ≃ κ) (A : κ → ℂ) :
    arrayNorm (A ∘ e) = arrayNorm A :=
  congrArg Real.sqrt (e.sum_comp (fun j => ‖A j‖ ^ 2))

theorem arrayNorm_add_le (A B : ι → ℂ) :
    arrayNorm (A + B) ≤ arrayNorm A + arrayNorm B := by
  have h (C : ι → ℂ) : arrayNorm C = ‖(WithLp.toLp 2 C : EuclideanSpace ℂ ι)‖ := by
    rw [EuclideanSpace.norm_eq]
    rfl
  rw [h, h, h]
  exact norm_add_le (WithLp.toLp 2 A : EuclideanSpace ℂ ι) (WithLp.toLp 2 B)

theorem arraySq_tensor (A : ι → ℂ) (B : κ → ℂ) :
    arraySq (arrayTensor A B) = arraySq A * arraySq B := by
  simp only [arraySq, Fintype.sum_prod_type, arrayTensor, norm_mul, mul_pow,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem arrayNorm_tensor (A : ι → ℂ) (B : κ → ℂ) :
    arrayNorm (arrayTensor A B) = arrayNorm A * arrayNorm B := by
  unfold arrayNorm
  rw [arraySq_tensor, Real.sqrt_mul (arraySq_nonneg A)]

theorem arraySq_power (A : ι → ℂ) (n : ℕ) :
    arraySq (arrayPower A n) = arraySq A ^ n := by
  simp only [arraySq, arrayPower, norm_prod, ← Finset.prod_pow]
  calc
    _ = ∏ _j : Fin n, ∑ i : ι, ‖A i‖ ^ 2 :=
      (Fintype.prod_sum (fun _ : Fin n => fun i : ι => ‖A i‖ ^ 2)).symm
    _ = _ := by simp

theorem arrayNorm_power (A : ι → ℂ) (n : ℕ) :
    arrayNorm (arrayPower A n) = arrayNorm A ^ n := by
  apply (sq_eq_sq₀ (arrayNorm_nonneg _) (pow_nonneg (arrayNorm_nonneg _) _)).mp
  rw [arrayNorm_sq, arraySq_power, ← pow_mul, Nat.mul_comm, pow_mul, arrayNorm_sq]

end
end Q484.Spectral
