import Q484.HeightGrid.MarkWordError

namespace Q484.Signed
open Q484.HeightGrid

variable {F K X Y Z : Type} [Field F] [NormedField K] [IsUltrametricDist K]
    [Fintype X] {δ C : ℝ}

/-- Right multiplication preserves the entrywise error bound up to the
size of the common right factor, independently of the inner dimension. -/
theorem cm_mark_right_residual_rect (A : Matrix Y X F) (σ : F →+* K)
    (D : Matrix Y X K) (corr : Matrix X Z F)
    (he : ∀ i j, ‖σ (A i j) - D i j‖ ≤ δ)
    (hc : ∀ i j, ‖σ (corr i j)‖ ≤ C)
    (hd : 0 ≤ δ) (hC : 0 ≤ C) (i : Y) (j : Z) :
    ‖σ ((A * corr) i j) - (D * corr.map σ) i j‖ ≤ δ * C := by

  have hm : σ ((A * corr) i j) = (A.map σ * corr.map σ) i j := by
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply]
  rw [hm, ← Matrix.sub_apply, ← Matrix.sub_mul]
  exact mark_mul_bound (P := A.map σ - D) (Q := corr.map σ)
    hd hC
    (fun a b => he a b) (fun a b => hc a b) i j

theorem cm_mark_right_residual (A : Matrix X X F) (σ : F →+* K)
    (D : Matrix X X K) (corr : Matrix X X F)
    (he : ∀ i j, ‖σ (A i j) - D i j‖ ≤ δ)
    (hc : ∀ i j, ‖σ (corr i j)‖ ≤ C)
    (i j : X) :
    ‖σ ((A * corr) i j) - (D * corr.map σ) i j‖ ≤ δ * C :=
  cm_mark_right_residual_rect A σ D corr he hc
    ((norm_nonneg _).trans (he i j)) ((norm_nonneg _).trans (hc i j)) i j

end Q484.Signed

