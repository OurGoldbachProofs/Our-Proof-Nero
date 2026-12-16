import Q484.Compression.Embedding

namespace Q484.Compression

variable {X Y Z R : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype R]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq R]

theorem mode_retraction (e : X ↪ Y) (U : Matrix Z X ℂ) (V : Matrix X Z ℂ)
    (h : U * V = 1) (F : Matrix R Y ℂ) (G : Matrix Y R ℂ) (hF : G * F = 1) :
    (U * (inclusion e).transpose * G) * (F * (inclusion e * V)) = 1 := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ G F, hF, Matrix.mul_one]
  exact padded_retraction e U V h

theorem mode_rank (e : X ↪ Y) (U : Matrix Z X ℂ) (V : Matrix X Z ℂ)
    (h : V * U = 1) (F : Matrix R Y ℂ) (G : Matrix Y R ℂ)
    (B : Matrix Z Z ℂ) (σ : Equiv.Perm Y) (c : ℂ)
    (bad : Finset Y)
    (good : ∀ j ∉ bad, ∃ x z, e x = j ∧ e z = σ j ∧ ∀ k, (B * U) k x = c * U k z) :
    (F * (inclusion e * V) * B * (U * (inclusion e).transpose * G) -
      F * Matrix.of (fun i j => if i = σ j then c else 0) * G).rank ≤ bad.card := by
  have aux (D E : Matrix Y Y ℂ) :
      (F * D * G - F * E * G).rank ≤ (D - E).rank := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have bound := (aux _ _).trans (padded_permutation_rank e U V h B σ c bad good)
  simpa only [Matrix.mul_assoc] using bound

end Q484.Compression
