import Q484.Rank.AffineIndependent

namespace Q484.Rank
open Matrix
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype J]

theorem scale_left_independent (x : I → L) (z : J → L)
    (h : AlgebraicIndependent K (Sum.elim x z)) (a : K) (ha : a ≠ 0) :
    AlgebraicIndependent K (Sum.elim (fun i => algebraMap K L a * x i) z) := by
  let c : I ⊕ J → K := Sum.elim (fun _ => a) (fun _ => 1)
  have hc : ∀ i, c i ≠ 0 := by intro i; cases i <;> simp [c,ha]
  have he : diagonal c * diagonal (fun i => (c i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    simp [hc, diagonal_one]
  have hv : (fun i => ∑ j, algebraMap K L (diagonal c i j) * Sum.elim x z j) =
      Sum.elim (fun i => algebraMap K L a * x i) z := by
    funext i
    rw [Finset.sum_eq_single i]
    · cases i <;> simp [c]
    · intro j _ hji
      simp [diagonal_apply_ne _ hji.symm]
    · simp
  rw [← hv]
  exact linear_generic _ _ he _ h

end Q484.Rank
