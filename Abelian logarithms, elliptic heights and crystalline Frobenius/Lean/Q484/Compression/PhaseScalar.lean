import Q484.Compression.DirectionLabel

namespace Q484.Compression

variable {A J τ : Type*} [Fintype A] [Fintype J] [Fintype τ] [DecidableEq τ]
    {N : ℕ} [NeZero N] (H : AddSubgroup (τ → ZMod N)) [Fintype H]

theorem phase_scalar (δ : A → J → τ → ℤ) (x : A → ℤ) (t : J → H)
    (d u : A → ℂ) (h : ∀ a, Complex.exp (u a) = d a * ∏ j, gridLabel H (δ a j) (t j)) :
    Complex.exp (∑ a, (x a : ℂ) * u a) =
      (∏ a, d a ^ x a) * ∏ j, gridLabel H (∑ a, x a • δ a j) (t j) := by
  classical
  have hp (a : A) : (∏ j, gridLabel H (δ a j) (t j)) ^ x a =
      ∏ j, gridLabel H (δ a j) (t j) ^ x a := by
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, mul_zpow, ih]
  have hg (j : J) : gridLabel H (∑ a, x a • δ a j) (t j) =
      ∏ a, gridLabel H (δ a j) (t j) ^ x a := by
    have he : (∑ a, x a • δ a j) = directionDelta (fun a => δ a j) x := by
      funext k
      rw [Finset.sum_apply, directionDelta]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
    rw [he, gridLabel_directionDelta]
  rw [Complex.exp_sum]
  simp only [Complex.exp_int_mul, h, mul_zpow, hp, hg, Finset.prod_mul_distrib]
  exact congrArg (fun z : ℂ => (∏ a, d a ^ x a) * z) Finset.prod_comm

end Q484.Compression
