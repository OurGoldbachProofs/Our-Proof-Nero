import Mathlib

/-! Rectangular compression, lines 569–576. The input `v i` is the
sup norm of the i-th nonzero integral basis vector. The parameter
`t` specializes to 2ak. The budget is hypothesis (budget) of the paper. -/

noncomputable section
namespace Q484.Tensor

variable {w : ℕ} {v : Fin w → ℝ} {D t η d m : ℝ}

theorem integral_side_norm_ge_one {b : ℕ} (x : Fin b → ℤ) (hx : x ≠ 0) :
    1 ≤ ‖x‖ := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  refine le_trans ?_ (norm_le_pi_norm x j)
  rw [Int.norm_eq_abs]
  rcases lt_or_gt_of_ne hj with hn | hp
  · have h : (1 : ℤ) ≤ -(x j) := by omega
    exact le_trans (by exact_mod_cast h) (neg_le_abs (x j : ℝ))
  · have h : (1 : ℤ) ≤ x j := by omega
    exact le_trans (by exact_mod_cast h) (le_abs_self (x j : ℝ))

def sideMultiplier (v : Fin w → ℝ) (D t η : ℝ) (i : Fin w) : ℕ :=
  ⌈v i * D ^ (t + η / (2 * (w : ℝ)))⌉₊

private theorem side_prod_ge_one (hv : ∀ i, 1 ≤ v i) (s : Finset (Fin w)) :
    1 ≤ ∏ i ∈ s, v i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact one_le_mul_of_one_le_of_one_le (hv i) ih

theorem side_norm_le (hv : ∀ i, 1 ≤ v i) (hD : 1 ≤ D)
    (ht : 0 ≤ t) (hη : 0 ≤ η)
    (budget : D ^ (η + t * (w : ℝ)) * (∏ i, v i) ≤ d)
    (hd : d ≤ m) (i : Fin w) : v i ≤ m := by
  have hrest : 1 ≤ ∏ j ∈ Finset.univ.erase i, v j :=
    side_prod_ge_one hv _
  have hprod : 1 ≤ ∏ j, v j := side_prod_ge_one hv _
  calc
    v i ≤ v i * (∏ j ∈ Finset.univ.erase i, v j) :=
      le_mul_of_one_le_right (zero_le_one.trans (hv i)) hrest
    _ = ∏ j, v j := Finset.mul_prod_erase _ v (Finset.mem_univ i)
    _ ≤ D ^ (η + t * (w : ℝ)) * (∏ j, v j) :=
      le_mul_of_one_le_left (zero_le_one.trans hprod) (Real.one_le_rpow hD (by positivity))
    _ ≤ m := budget.trans hd

theorem side_scale_le (v : Fin w → ℝ) (D t η : ℝ) (i : Fin w) :
    v i * D ^ (t + η / (2 * (w : ℝ))) ≤ (sideMultiplier v D t η i : ℝ) :=
  Nat.le_ceil _

theorem side_multiplier_pos (hv : ∀ i, 1 ≤ v i) (hD : 1 ≤ D)
    (ht : 0 ≤ t) (hη : 0 ≤ η) (i : Fin w) :
    0 < sideMultiplier v D t η i := by
  have h : (1 : ℝ) ≤ (sideMultiplier v D t η i : ℝ) :=
    (one_le_mul_of_one_le_of_one_le (hv i)
      (Real.one_le_rpow hD (by positivity))).trans (side_scale_le v D t η i)
  exact_mod_cast (zero_lt_one.trans_le h)

private theorem rounded_product_le (hv : ∀ i, 1 ≤ v i) {s : ℝ} (hs : 1 ≤ s) :
    (∏ i, (⌈v i * s⌉₊ : ℝ)) ≤ (2 : ℝ) ^ w * ((∏ i, v i) * s ^ w) := by
  calc
    _ ≤ ∏ i, (2 : ℝ) * (v i * s) := by
      have aux (u : Finset (Fin w)) :
          (∏ i ∈ u, (⌈v i * s⌉₊ : ℝ)) ≤ ∏ i ∈ u, (2 : ℝ) * (v i * s) := by
        induction u using Finset.induction_on with
        | empty => simp
        | @insert i u hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi]
          have h := one_le_mul_of_one_le_of_one_le (hv i) hs
          have hc := Nat.ceil_lt_add_one (zero_le_one.trans h)
          exact mul_le_mul (by linarith) ih (by positivity) (by linarith)
      exact aux Finset.univ
    _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]

theorem side_product_le (hw : 0 < w) (hv : ∀ i, 1 ≤ v i) (hD : 1 ≤ D)
    (ht : 0 ≤ t) (hη : 0 ≤ η)
    (budget : D ^ (η + t * (w : ℝ)) * (∏ i, v i) ≤ d) :
    ((∏ i, sideMultiplier v D t η i : ℕ) : ℝ) ≤
      (2 : ℝ) ^ w * d * D ^ (-η / 2) := by
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hwpos : 0 < (w : ℝ) := by exact_mod_cast hw
  have hpow : (D ^ (t + η / (2 * (w : ℝ)))) ^ w =
      D ^ (η + t * (w : ℝ)) * D ^ (-η / 2) := by
    rw [← Real.rpow_mul_natCast hDpos.le, ← Real.rpow_add hDpos]
    congr 1
    field_simp
    ring
  rw [Nat.cast_prod]
  unfold sideMultiplier
  calc
    _ ≤ (2 : ℝ) ^ w * ((∏ i, v i) * (D ^ (t + η / (2 * (w : ℝ)))) ^ w) :=
      rounded_product_le hv (Real.one_le_rpow hD (by positivity))
    _ = (2 : ℝ) ^ w * (D ^ (η + t * (w : ℝ)) * (∏ i, v i)) * D ^ (-η / 2) := by
      rw [hpow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left budget (by positivity)) (by positivity)

/-- Apply to the images of the lattice and its saturated sublattice modulo N. -/
theorem subgroup_side_norm_le {G : Type*} [AddCommGroup G] [Finite G]
    (S W : AddSubgroup G) {b : ℕ} (x : Fin w → Fin b → ℤ)
    (hx : ∀ i, x i ≠ 0) (hD : 1 ≤ D) (ht : 0 ≤ t) (hη : 0 ≤ η)
    (budget : D ^ (η + t * (w : ℝ)) * (∏ i, ‖x i‖) ≤ ((S ⊔ W).index : ℝ))
    (i : Fin w) : ‖x i‖ ≤ (S.index : ℝ) := by
  have hindex : (S ⊔ W).index ≤ S.index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero S.index_ne_zero_of_finite)
      (AddSubgroup.index_dvd_of_le le_sup_left)
  exact side_norm_le (v := fun j => ‖x j‖)
    (fun j => integral_side_norm_ge_one (x j) (hx j)) hD ht hη budget
    (by exact_mod_cast hindex) i

theorem integral_side_product_le {b : ℕ} (x : Fin w → Fin b → ℤ)
    (hw : 0 < w) (hx : ∀ i, x i ≠ 0) (hD : 1 ≤ D)
    (ht : 0 ≤ t) (hη : 0 ≤ η)
    (budget : D ^ (η + t * (w : ℝ)) * (∏ i, ‖x i‖) ≤ d) :
    ((∏ i, sideMultiplier (fun j => ‖x j‖) D t η i : ℕ) : ℝ) ≤
      (2 : ℝ) ^ w * d * D ^ (-η / 2) :=
  side_product_le hw (fun i => integral_side_norm_ge_one (x i) (hx i)) hD ht hη budget

end Q484.Tensor
