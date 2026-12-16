import Q484.Tensor.Rank

namespace Q484.Smooth
open Matrix
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem globalCompose (C : Matrix X Y ℂ) (D : Matrix Y X ℂ) (P Q : Matrix Y Y ℂ)
    (hC : C * D = 1) (hD : D * C = 1) (hP : P * Q = 1) (hQ : Q * P = 1)
    (Z : Matrix X X ℂ) (T W : Matrix Y Y ℂ) {J L a b : ℕ}
    (hZ : J * (Z - C * T * D).rank ≤ a) (hT : L * (T - P * W * Q).rank ≤ b) :
    (C * P) * (Q * D) = 1 ∧ (Q * D) * (C * P) = 1 ∧
      L * J * (Z - (C * P) * W * (Q * D)).rank ≤ L * a + J * b := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hP, Matrix.one_mul, hC]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hD, Matrix.one_mul, hQ]
  · have he : Z - (C * P) * W * (Q * D) =
        (Z - C * T * D) + C * (T - P * W * Q) * D := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [he]
    have hr := (Tensor.rankSumBound (Z - C * T * D) (C * (T - P * W * Q) * D)).trans
      (Nat.add_le_add_left ((Matrix.rank_mul_le_left _ _).trans
        (Matrix.rank_mul_le_right _ _)) _)
    refine (Nat.mul_le_mul_left (L * J) hr).trans ?_
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm L J, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left L hZ) (Nat.mul_le_mul_left J hT)

end Q484.Smooth
