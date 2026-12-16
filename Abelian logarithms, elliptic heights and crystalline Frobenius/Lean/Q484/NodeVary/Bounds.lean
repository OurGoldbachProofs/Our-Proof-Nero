import Q484.Tensor.Sides

namespace Q484.NodeVary
open Q484.Tensor

theorem bounds {ι V : Type} [Fintype ι] [AddCommGroup V] [Finite V]
    {w b M : ℕ} {D t : ℝ} (S W : AddSubgroup V)
    (A : Matrix ι (Fin w) ℤ) (B : Matrix (Fin w) ι ℤ) (e : Fin b ≃ ι)
    (hBA : B * A = 1) (hD : 1 ≤ D) (ht : 0 ≤ t) (hi : S.index = M) :
    let x := fun i y => A (e y) i
    D ^ ((1/2:ℝ) + t * (w : ℝ)) * (∏ i, ‖x i‖) ≤ ((S ⊔ W).index : ℝ) →
    (∀ i, ‖x i‖ ≤ (2:ℝ)^(M^2)) ∧
    (∀ i, sideMultiplier (fun j => ‖x j‖) D t (1/2) i ≤ M) := by
  intro x budget
  have hx : ∀ i, x i ≠ 0 := by
    intro i h
    have hzero (y : ι) : A y i = 0 := by
      obtain ⟨z,rfl⟩ := e.surjective y
      exact congrFun h z
    have he := congrArg (fun C : Matrix (Fin w) (Fin w) ℤ => C i i) hBA
    simp [Matrix.mul_apply,hzero] at he
  constructor
  · intro i
    have hu := subgroup_side_norm_le S W x hx hD ht (by norm_num : (0:ℝ) ≤ 1/2) budget i
    rw [hi] at hu
    apply hu.trans
    have hm : M ≤ M^2 := by nlinarith
    exact_mod_cast hm.trans (Nat.lt_two_pow_self (n := M^2)).le
  intro i
  have hw : (1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w from Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt)))
  have hexp : t + (1/2:ℝ)/(2*w) ≤ 1/2 + t*w := by
    have h := div_le_self (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : (1:ℝ) ≤ 2*w)
    linarith [le_mul_of_one_le_right ht hw]
  have hprod : ‖x i‖ ≤ ∏ j, ‖x j‖ := by
    exact side_norm_le (v := fun j => ‖x j‖)
      (fun j => integral_side_norm_ge_one _ (hx j)) (le_refl (1:ℝ))
      (le_refl (0:ℝ)) (le_refl (0:ℝ))
      (d := ∏ j, ‖x j‖) (by simp) le_rfl i
  have hidx : (S ⊔ W).index ≤ S.index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero S.index_ne_zero_of_finite)
      (AddSubgroup.index_dvd_of_le le_sup_left)
  apply Nat.ceil_le.mpr
  rw [mul_comm]
  exact (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hD hexp) hprod (norm_nonneg _)
    (by positivity)).trans (budget.trans (Nat.cast_le.mpr (hidx.trans_eq hi)))

end Q484.NodeVary
#print axioms Q484.NodeVary.bounds

