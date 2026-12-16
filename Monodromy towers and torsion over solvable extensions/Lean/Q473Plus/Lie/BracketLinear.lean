import Q473Plus.Lie.BracketTensor
namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas
variable {r : ℕ} {σ R : Type} [CommRing R]
    (b : Fin r → Fin r → Fin r → Formula ℤ σ)
    (f : Fin r → Formula ℤ σ) (ev : MvPolynomial σ ℤ →+* R)
    (x : Fin (3*r) → R)

theorem linear_row (t : Fin 3) (k : Fin r) :
    (∑ i, ev (poly id ((bracketTensor b f).L (pos3 t k) i)) * x i) =
      (weight t : R) * x (pos3 (mate t) k) := by
  rw [sum_blocks,Finset.sum_eq_single (mate t)]
  · rw [Finset.sum_eq_single k]
    · simp [bracketTensor,poly]
    · intro i _ hi
      simp [bracketTensor,hi,poly]
    · simp
  · intro u _ hu
    simp [bracketTensor,hu,poly]
  · simp

theorem boundary_row (t : Fin 3) (k j : Fin r) :
    (∑ i, ev (poly id ((bracketTensor b f).E k i (pos3 t j))) * x i) =
    ∑ i, ev (poly id (b k i j)) * x (pos3 t i) := by
  rw [sum_blocks,Finset.sum_eq_single t]
  · simp [bracketTensor]
  · intro u _ hu
    simp [bracketTensor,hu,poly]
  · simp

theorem residual_row (t : Fin 3) (k : Fin r) :
    (∑ i, ((∑ j, ev (poly id ((bracketTensor b f).B (pos3 t k) i j)) * x i * x j) -
      ev (poly id ((bracketTensor b f).L (pos3 t k) i)) * 1 * x i)) =
    (∑ i, ∑ j, ev (poly id (b k i j)) * x (pos3 (t+1) i) * x (pos3 (t+2) j)) -
      (weight t : R) * x (pos3 (mate t) k) := by
  simp only [mul_one,Finset.sum_sub_distrib,bracket_row,linear_row]

end Q473Plus.Lie.Grid
