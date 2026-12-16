import Q473Plus.Effect.IntegralSwap
import Q473Plus.Effect.Tensor

namespace Q473Plus.Effect.Swap
open Q473Plus.Lie.Primes

variable {N J K : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
    [Field K] {r : ℕ}

def standard (C : Coordinates J) (t : C.units) : Matrix J J K :=
  Matrix.of (unitEntry C t.val)

def standardDual (C : Coordinates J) (t : C.units) : Matrix J J K :=
  Matrix.of fun i j => (unitEntry C (t.val.1,t.val.2.2,t.val.2.1) i j : K) *
    (C.mult t.val.1 : K)⁻¹

theorem unit_sum (C : Coordinates J) :
    (∑ t : C.units, pairMatrix (standard C t) (standardDual C t)) =
      (splitSwap C : Matrix _ _ K) := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp only [Matrix.sum_apply, pairMatrix, standard, standardDual, Matrix.of_apply,
    splitSwap]
  exact Finset.sum_attach C.units (fun t =>
    (unitEntry C t i a : K) *
      (unitEntry C (t.1,t.2.2,t.2.1) j b * (C.mult t.1 : K)⁻¹))

def matrixDual (e : Fin r → Matrix N N ℤ)
    (B : Matrix (Fin r) (Fin r) K) (t : Fin r) : Matrix N N K :=
  Matrix.of fun i j => ∑ k, B t k * (e k i j : K)

theorem integral_sum (e : Fin r → Matrix N N ℤ) (B : Matrix (Fin r) (Fin r) K) :
    (∑ t, pairMatrix ((Int.castRingHom K).mapMatrix (e t)) (matrixDual e B t)) =
      integralTensor e B := by
  ext ⟨i,j⟩ ⟨a,b⟩
  rw [Matrix.sum_apply]
  rfl

theorem split_change (C : Coordinates J) (e : Fin r → Matrix N N ℤ)
    (B : Matrix (Fin r) (Fin r) K) (P : Matrix J N K)
    (U : Matrix (Fin r) C.units K) (V : Matrix C.units (Fin r) K)
    (hUV : V * U = 1)
    (he : ∀ t, P * (Int.castRingHom K).mapMatrix (e t) =
      (∑ u, U t u • standard C u) * P)
    (hd : ∀ t, P * matrixDual e B t = (∑ u, V u t • standardDual C u) * P) :
    pairMatrix P P * integralTensor e B = splitSwap C * pairMatrix P P := by
  rw [← integral_sum, ← unit_sum]
  refine pairMatrix_change P _ _ _ _ _ _ U V hUV he hd ?_ ?_
  · intro t i a
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · intro t j b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

end Q473Plus.Effect.Swap
