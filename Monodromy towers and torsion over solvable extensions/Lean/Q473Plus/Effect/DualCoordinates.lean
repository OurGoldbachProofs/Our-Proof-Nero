import Q473Plus.Effect.SplitCoordinates

namespace Q473Plus.Effect.Swap

variable {I J K N : Type} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype N] [DecidableEq N]

theorem inverse_gram_coordinates
    (U : Matrix I J K) (V : Matrix J I K) (H W : Matrix J J K)
    (B : Matrix I I K) (h : B * (U * H * U.transpose) = 1)
    (inv : V * U = 1) (hw : H * W = 1) :
    B * U = V.transpose * W := by
  calc
    _ = B * (U * H * U.transpose) * (V.transpose * W) := by
      rw [Matrix.mul_assoc B, Matrix.mul_assoc (U * H), ← Matrix.mul_assoc U.transpose,
        ← Matrix.transpose_mul, inv, Matrix.transpose_one, Matrix.one_mul,
        Matrix.mul_assoc U, hw, Matrix.mul_one]
    _ = _ := by rw [h, Matrix.one_mul]

theorem expand_coordinates (A : Matrix I J K) (f : J → Matrix N N K)
    (c : I → K) :
    (∑ i, c i • (∑ j, A i j • f j)) =
      ∑ j, (∑ i, c i * A i j) • f j := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem dual_representation {r : ℕ} (C : Coordinates J)
    (P : Matrix J N K) (e : Fin r → Matrix N N ℤ)
    (U : Matrix (Fin r) C.units K) (V : Matrix C.units (Fin r) K)
    (H W : Matrix C.units C.units K) (B : Matrix (Fin r) (Fin r) K)
    (h : B * (U * H * U.transpose) = 1) (inv : V * U = 1) (hw : H * W = 1)
    (unitsDual : ∀ u, (standardDual C u : Matrix J J K) = ∑ v, W u v • standard C v)
    (he : ∀ t, P * (Int.castRingHom K).mapMatrix (e t) =
      (∑ u, U t u • standard C u) * P) (t : Fin r) :
    P * matrixDual e B t = (∑ u, V u t • standardDual C u) * P := by
  have heq : matrixDual e B t = ∑ k, B t k • (Int.castRingHom K).mapMatrix (e k) := by
    ext i j
    simp only [matrixDual, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  rw [heq, Matrix.mul_sum]
  have move (s : K) (X : Matrix J J K) : s • (X * P) = (s • X) * P := by
    rw [Matrix.smul_mul]
  have push (i : Fin r) :
      P * (B t i • (Int.castRingHom K).mapMatrix (e i)) =
      (B t i • (∑ u, U i u • standard C u)) * P := by
    rw [Matrix.mul_smul, he]
    exact move (B t i) (∑ u, U i u • (standard C u : Matrix J J K))
  simp only [push, unitsDual]
  have factor (f : Fin r → Matrix J J K) :
      (∑ i, f i * P) = (∑ i, f i) * P := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  refine (factor (fun i => B t i • (∑ u, U i u • standard C u))).trans ?_
  congr 1
  erw [expand_coordinates U (standard C) (fun i => B t i),
    expand_coordinates W (standard C) (fun u => V u t)]
  apply Finset.sum_congr rfl
  intro j _
  have eq := congrArg (fun A : Matrix (Fin r) C.units K => A t j)
    (inverse_gram_coordinates U V H W B h inv hw)
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at eq
  rw [eq]

end Q473Plus.Effect.Swap
