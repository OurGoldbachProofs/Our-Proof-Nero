import Q473Plus.Effect.Column

namespace Q473Plus.Effect.Coleman
open Q473.Polar Matrix
open scoped Matrix
variable {R : Type*} [NormedRing R] [NormedSpace ℚ R] [StarRing R]

theorem square_gram (A : Matrix (Fin 4) (Fin 4) R) (x : Fin 4 → R) :
    square (A *ᵥ x) = star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) := by
  change star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = _
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

theorem square_pullback (A B F : Matrix (Fin 4) (Fin 4) R)
    (polar : Fᴴ * (Bᴴ * B) * F = Aᴴ * A) (x : Fin 4 → R) :
    square (B *ᵥ (F *ᵥ x)) = square (A *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, square_gram, square_gram, Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc Fᴴ Bᴴ B, polar]

def actionMatrix (T : (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R)) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j => T (Pi.single j (1:R)) i

theorem actionMatrix_apply (T : (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R))
    (comm : ∀ x : Fin 4 → R, ∀ a : R, T (fun i => x i * a) = fun i => T x i * a)
    (x : Fin 4 → R) : actionMatrix T *ᵥ x = T x := by
  have split : (∑ j : Fin 4, (fun i => (Pi.single j (1:R) : Fin 4 → R) i * x j)) = x := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← split, map_sum]
  funext i
  simp only [Finset.sum_apply, comm, actionMatrix, Matrix.mulVec, Matrix.of_apply, dotProduct]

end Q473Plus.Effect.Coleman

