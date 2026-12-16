import Mathlib

namespace Q484.Local
open Filter

variable {ι K : Type*} [NormedField K]

private theorem omittedSumBound (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (f : ι → K) (s : Finset ι) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (ultra _ _).trans (max_le (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Lines 980–996, for one fixed jet coefficient. The Gauss majorant M
includes the inverse jet radius to the jet degree. The chart expansion
supplies the sum identity and the bound on the evaluated monomials. -/
theorem taylorGaussTail (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (c mon : ι → K) (degree : ι → ℕ) (A : ℕ) (keep : Finset ι)
    (trunc : ∀ i, degree i ≤ A → i ∈ keep)
    {M r δ : ℝ} (hm : 0 ≤ M) (hr : 0 ≤ r) (margin : r < δ)
    (gauss : ∀ i, ‖c i‖ * δ ^ degree i ≤ M)
    (eval : ∀ i, ‖mon i‖ ≤ r ^ degree i)
    {value : K} (series : HasSum (fun i => c i * mon i) value) :
    ‖(∑ i ∈ keep, c i * mon i) - value‖ ≤ M * (r / δ) ^ (A + 1) := by
  classical
  have hd : 0 < δ := hr.trans_lt margin
  have hq : 0 ≤ r / δ := div_nonneg hr hd.le
  rw [norm_sub_rev]
  have lim : Tendsto (fun s : Finset ι => ∑ i ∈ s, c i * mon i)
      atTop (nhds value) := series
  apply le_of_tendsto (lim.sub_const (∑ i ∈ keep, c i * mon i)).norm
  filter_upwards [eventually_ge_atTop keep] with s hs
  change ‖(∑ i ∈ s, c i * mon i) - ∑ i ∈ keep, c i * mon i‖ ≤ _
  rw [← Finset.sum_sdiff_eq_sub hs]
  apply omittedSumBound ultra _ _ (mul_nonneg hm (pow_nonneg hq _))
  intro i hi
  have hi' : A + 1 ≤ degree i :=
    Nat.lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hi).2 (trunc i h))
  calc
    ‖c i * mon i‖ ≤ ‖c i‖ * r ^ degree i := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (eval i) (norm_nonneg _)
    _ = (‖c i‖ * δ ^ degree i) * (r / δ) ^ degree i := by
      rw [div_pow, ← mul_div_assoc, mul_right_comm]
      exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hd.ne')).symm
    _ ≤ M * (r / δ) ^ (A + 1) :=
      mul_le_mul (gauss i)
        (pow_le_pow_of_le_one hq ((div_lt_one hd).mpr margin).le hi')
        (pow_nonneg hq _) hm

end Q484.Local
