import Mathlib

namespace Q484.Smooth

theorem sliceEntry_sum {W D : Type*} [Fintype W] [Fintype D]
    [DecidableEq W] [DecidableEq D] (a b : D → W → W → ℂ) :
    (∑ x : W × (D × W) × (D × W),
      ‖(if x.2.1 = x.2.2 then a x.2.1.1 x.2.1.2 x.1 else 0) -
        (if x.2.1 = x.2.2 then b x.2.1.1 x.2.1.2 x.1 else 0)‖) =
      ∑ d, ∑ y, ∑ w, ‖a d y w - b d y w‖ := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ w : W, ∑ p : D × W, ‖a p.1 p.2 w - b p.1 p.2 w‖ := by
      apply Finset.sum_congr rfl
      intro w _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hq
        simp [Ne.symm hq]
      · simp
    _ = _ := by rw [Finset.sum_comm, Fintype.sum_prod_type]

end Q484.Smooth
