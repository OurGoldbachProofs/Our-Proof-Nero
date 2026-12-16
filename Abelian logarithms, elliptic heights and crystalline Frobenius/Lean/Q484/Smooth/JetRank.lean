import Q484.Smooth.Jet
import Q484.Smooth.ArcRank

namespace Q484.Smooth

open Matrix

variable {J : ℕ}

noncomputable def jetCharacters (z : Fin J → ℂ) : Matrix (Fin J) (Fin J) ℂ :=
  Matrix.of fun i j => jetColumn J (z j) i

/-- In a whole block, all frequencies lose the same terminal rows. -/
theorem jetCharacters_rank (z : Fin J → ℂ) (r : ℕ) :
    (jetDerivative ℂ J ^ r * jetCharacters z -
      jetCharacters z * Matrix.diagonal (fun j => z j ^ r)).rank ≤ r := by
  refine (rank_gridRows _ (Finset.Ico (J - r) J) ?_).trans ?_
  · intro i hi j
    have h : i.val + r < J := by
      simp only [Finset.mem_Ico] at hi
      omega
    rw [Matrix.sub_apply, Matrix.mul_diagonal, sub_eq_zero]
    change ((jetDerivative ℂ J ^ r) *ᵥ jetColumn J (z j)) i =
      jetColumn J (z j) i * z j ^ r
    rw [jetDerivative_pow, if_pos h, mul_comm]
  · rw [Nat.card_Ico]
    omega

end Q484.Smooth
