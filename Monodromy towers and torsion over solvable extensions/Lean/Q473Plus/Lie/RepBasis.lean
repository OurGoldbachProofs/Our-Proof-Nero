import Mathlib

namespace Q473Plus.Lie.Grid
variable {R : Type} [CommRing R] {r d : ℕ}

def repLin (M : Fin r → Matrix (Fin d) (Fin d) R) :
    (Fin r → R) →ₗ[R] Matrix (Fin d) (Fin d) R where
  toFun x := ∑ i, x i • M i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, smul_smul]

theorem repLin_apply (M : Fin r → Matrix (Fin d) (Fin d) R) (x : Fin r → R) :
    repLin M x = ∑ i, x i • M i := rfl

@[simp] theorem repLin_single (M : Fin r → Matrix (Fin d) (Fin d) R) (i : Fin r) :
    repLin M (Pi.single i 1) = M i := by
  rw [repLin_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply,hj,Ne.symm hj]
  · simp

theorem rep_of_basis {A : Type} [Ring A] [Algebra R A]
    (B : (Fin r → R) →ₗ[R] (Fin r → R) →ₗ[R] (Fin r → R))
    (ρ : (Fin r → R) →ₗ[R] A)
    (basis : ∀ i j, ρ (B (Pi.single i 1) (Pi.single j 1)) =
      ρ (Pi.single i 1) * ρ (Pi.single j 1) - ρ (Pi.single j 1) * ρ (Pi.single i 1))
    (x y : Fin r → R) : ρ (B x y) = ρ x * ρ y - ρ y * ρ x := by
  have expand (v : Fin r → R) : (∑ i, v i • (Pi.single i (1:R) : Fin r → R)) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have left (i : Fin r) : ρ (B (Pi.single i 1) y) =
      ρ (Pi.single i 1) * ρ y - ρ y * ρ (Pi.single i 1) := by
    rw [← expand y]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, basis, smul_sub, smul_mul_assoc, mul_smul_comm]
  rw [← expand x]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_smul,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, left,
    smul_sub, smul_mul_assoc, mul_smul_comm]

end Q473Plus.Lie.Grid
