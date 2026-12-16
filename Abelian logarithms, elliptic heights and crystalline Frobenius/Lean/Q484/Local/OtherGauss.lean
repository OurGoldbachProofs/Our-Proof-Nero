import Mathlib

namespace Q484.Local
open NumberField

theorem otherGauss {F σ : Type} [Field F] [NumberField F]
    (v : FinitePlace F) (z : σ → F) (hz : ∀ a, v (z a) ≤ 1)
    (f : MvPolynomial σ F) (B : ℝ) (h : ∀ m, v (f.coeff m) ≤ Real.exp B) :
    v (MvPolynomial.eval z f) ≤ Real.exp B := by
  classical
  rw [MvPolynomial.eval_eq]
  let term := fun m : σ →₀ ℕ => f.coeff m * ∏ a ∈ m.support, z a ^ m a
  have ht (m : σ →₀ ℕ) : v (term m) ≤ Real.exp B := by
    unfold term
    rw [map_mul, map_prod]
    refine (mul_le_of_le_one_right (NonnegHomClass.apply_nonneg v _) ?_).trans (h m)
    refine le_trans ?_ (show (∏ _a ∈ m.support, (1 : ℝ)) ≤ 1 by simp)
    refine Finset.prod_le_prod₀ (fun _ _ => NonnegHomClass.apply_nonneg v _) ?_
    intro a _
    rw [map_pow]
    exact pow_le_one₀ (NonnegHomClass.apply_nonneg v _) (hz a)
  suffices ∀ s : Finset (σ →₀ ℕ), v (∑ m ∈ s, term m) ≤ Real.exp B from this f.support
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, map_zero]; exact (Real.exp_pos _).le
  | @insert m s hm ih =>
    rw [Finset.sum_insert hm]
    exact (map_add_le_max v _ _).trans (max_le (ht m) ih)

end Q484.Local
