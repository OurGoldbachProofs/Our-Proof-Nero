import Q484.Tensor.Sides

/-! Lines 282–293. The basis is chosen with sup norms bounded by B(W).
The distance test does not enter this numerical implication. -/
namespace Q484.Tensor
open Filter Asymptotics

theorem test_exponent_le {b k w : ℕ} (hb : 0 < b) (hk : 0 < k) (hw : w ≤ b) :
    2 * (1 / (100 * (b : ℝ) * k)) * k * w ≤ (1 : ℝ) / 50 := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hw' : (w : ℝ) ≤ b := by exact_mod_cast hw
  calc
    _ = (w : ℝ) / (50 * b) := by
      field_simp
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity : 0 < 50 * (b : ℝ))]
      linarith

theorem test_product_budget {b w k : ℕ} (hb : 0 < b) (hk : 0 < k)
    (hw : w ≤ b) (x : Fin w → Fin b → ℤ) (hx : ∀ i, x i ≠ 0)
    {B D d : ℝ} (hB : 0 < B) (hmax : ∀ i, ‖x i‖ ≤ B)
    (hD : 1 ≤ D) (hd : D ≤ d)
    (hlog : Real.log B ≤ 1 / (4 * (b : ℝ)) * Real.log D) :
    D ^ ((1 : ℝ) / 2 + 2 * (1 / (100 * (b : ℝ) * k)) * k * w) *
      (∏ i, ‖x i‖) ≤ d := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hD' := zero_lt_one.trans_le hD
  have hlogD := Real.log_nonneg hD
  have hnr (i : Fin w) : 0 < ‖x i‖ := norm_pos_iff.mpr (hx i)
  have hp : 0 < ∏ i, ‖x i‖ := Finset.prod_pos fun i _ => hnr i
  have hsum : (∑ i, Real.log ‖x i‖) ≤ (1 : ℝ) / 4 * Real.log D := by
    calc
      _ ≤ ∑ _i : Fin w, 1 / (4 * (b : ℝ)) * Real.log D :=
        Finset.sum_le_sum fun i _ =>
          ((Real.log_le_log_iff (hnr i) hB).mpr (hmax i)).trans hlog
      _ = (w : ℝ) * (1 / (4 * (b : ℝ)) * Real.log D) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (b : ℝ) * (1 / (4 * (b : ℝ)) * Real.log D) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by positivity)
      _ = _ := by field_simp
  apply le_trans _ hd
  apply (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hD' _) hp) hD').mp
  rw [Real.log_mul (Real.rpow_pos_of_pos hD' _).ne' hp.ne', Real.log_rpow hD',
    Real.log_prod (fun i _ => (hnr i).ne')]
  have h := mul_le_mul_of_nonneg_right (test_exponent_le hb hk hw) hlogD
  linarith only [hsum, h, hlogD]

theorem moving_test_budget {ι : Type*} {l : Filter ι} {b k : ℕ}
    (hb : 0 < b) (hk : 0 < k) (w : ι → ℕ)
    (x : ∀ n, Fin (w n) → Fin b → ℤ) (B D d : ι → ℝ)
    (hw : ∀ᶠ n in l, 0 < w n ∧ w n ≤ b)
    (hx : ∀ᶠ n in l, ∀ i, x n i ≠ 0 ∧ ‖x n i‖ ≤ B n)
    (hD : ∀ᶠ n in l, 1 ≤ D n) (hd : ∀ᶠ n in l, D n ≤ d n)
    (hlog : (fun n => Real.log (B n)) =o[l] (fun n => Real.log (D n))) :
    ∀ᶠ n in l, D n ^ ((1 : ℝ) / 2 + 2 * (1 / (100 * (b : ℝ) * k)) * k * w n) *
      (∏ i, ‖x n i‖) ≤ d n := by
  have h := hlog.bound (by positivity : 0 < 1 / (4 * (b : ℝ)))
  filter_upwards [hw, hx, hD, hd, h] with n hn hx' hD' hd' h'
  have hfirst := hx' ⟨0, hn.1⟩
  have hB := (norm_pos_iff.mpr hfirst.1).trans_le hfirst.2
  apply test_product_budget hb hk hn.2 (x n) (fun i => (hx' i).1) hB
    (fun i => (hx' i).2) hD' hd'
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hD')] at h'
  exact (le_abs_self _).trans h'

/-- A uniform envelope for the basis norms allows arbitrary families of
nodes at each level. Both subgroups and the number of vectors may vary. -/
theorem uniform_subgroup_test_budget {ι : Type*} {l : Filter ι} {b k : ℕ}
    (hb : 0 < b) (hk : 0 < k) {J : ι → Type*} (N : ι → ℕ)
    (S W : ∀ n, J n → AddSubgroup (Fin b → ZMod (N n)))
    (w : ∀ n, J n → ℕ) (x : ∀ n j, Fin (w n j) → Fin b → ℤ)
    (B D : ι → ℝ)
    (hw : ∀ᶠ n in l, ∀ j, 0 < w n j ∧ w n j ≤ b)
    (hx : ∀ᶠ n in l, ∀ j i, x n j i ≠ 0 ∧ ‖x n j i‖ ≤ B n)
    (hD : ∀ᶠ n in l, 1 ≤ D n)
    (hd : ∀ᶠ n in l, ∀ j, D n ≤ ((S n j ⊔ W n j).index : ℝ))
    (hlog : (fun n => Real.log (B n)) =o[l] (fun n => Real.log (D n))) :
    ∀ᶠ n in l, ∀ j, D n ^ ((1 : ℝ) / 2 + 2 * (1 / (100 * (b : ℝ) * k)) * k * w n j) *
      (∏ i, ‖x n j i‖) ≤ ((S n j ⊔ W n j).index : ℝ) := by
  have h := hlog.bound (by positivity : 0 < 1 / (4 * (b : ℝ)))
  filter_upwards [hw, hx, hD, hd, h] with n hn hx' hD' hd' h'
  intro j
  have hfirst := hx' j ⟨0, (hn j).1⟩
  have hB := (norm_pos_iff.mpr hfirst.1).trans_le hfirst.2
  apply test_product_budget hb hk (hn j).2 (x n j) (fun i => (hx' j i).1) hB
    (fun i => (hx' j i).2) hD' (hd' j)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hD')] at h'
  exact (le_abs_self _).trans h'

end Q484.Tensor
