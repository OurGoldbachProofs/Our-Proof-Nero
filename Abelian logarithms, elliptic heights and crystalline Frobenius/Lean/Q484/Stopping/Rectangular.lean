import Mathlib

namespace Q484.Stopping

/-- Reindex rows of the sampling matrix by the equivalence matching
the group and its character labels, then use square matrix inversion. -/
theorem rectangular_rightInverse {I J K : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Field K]
    (e : I ≃ J) (A : Matrix I J K) (B : Matrix J I K) (h : B * A = 1) :
    A * B = 1 := by
  let X : Matrix I I K := Matrix.of fun i j => A i (e j)
  let Y : Matrix I I K := Matrix.of fun i j => B (e i) j
  have hy : Y * X = 1 := by
    ext i j
    change (B * A) (e i) (e j) = _
    simp [h, Matrix.one_apply]
  have hx : X * Y = 1 := mul_eq_one_comm.mp hy
  ext i j
  calc
    (A * B) i j = (X * Y) i j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact (Fintype.sum_equiv e (fun k => X i k * Y k j)
        (fun k => A i k * B k j) (fun _ => rfl)).symm
    _ = _ := by rw [hx]

end Q484.Stopping

namespace Q484.Stopping

theorem finite_character_norm {G : Type*} [Group G] [Fintype G]
    (a : G →* ℂˣ) (g : G) : ‖(a g : ℂ)‖ = 1 := by
  have h : (a g : ℂ) ^ orderOf g = 1 := by
    let b : G →* ℂ := (Units.coeHom ℂ).comp a
    change b g ^ orderOf g = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  apply (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    (orderOf_pos g).ne').mp
  rw [← norm_pow, h, norm_one, one_pow]

end Q484.Stopping

