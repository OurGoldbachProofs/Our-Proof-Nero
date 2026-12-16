import Mathlib

namespace Q484.Signed
open Filter

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Keep precisely the terms whose small-parameter order plus the degree
introduced by the jet change of variables is at most the cut. -/
noncomputable def cmShearedCut (a : ℕ → ℕ → K) (J L : ℕ) : K :=
  ∑ h ∈ Finset.range (L+1), ∑ j ∈ Finset.range (2*J+1),
    if h+j ≤ L then a h j else 0

theorem cm_sheared_cut_error (a : ℕ → ℕ → K) (J L : ℕ)
    {A r : ℝ} {v : K} (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hb : ∀ h j, j ≤ 2*J → ‖a h j‖ ≤ A * r^h)
    (hs : HasSum (fun h => ∑ j ∈ Finset.range (2*J+1), a h j) v) :
    ‖v - cmShearedCut a J L‖ ≤ A * r^(L+1-2*J) := by
  apply le_of_tendsto ((hs.tendsto_sum_nat.sub_const (cmShearedCut a J L)).norm)
  filter_upwards [eventually_ge_atTop (L+1)] with n hn
  change ‖(∑ h ∈ Finset.range n, ∑ j ∈ Finset.range (2*J+1), a h j) -
    cmShearedCut a J L‖ ≤ _
  have he : cmShearedCut a J L =
      ∑ h ∈ Finset.range n, ∑ j ∈ Finset.range (2*J+1), if h+j ≤ L then a h j else 0 := by
    apply Finset.sum_subset (Finset.range_mono hn)
    intro h _ hh
    rw [Finset.mem_range] at hh
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
  rw [he, ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro h _
  rw [← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro j hj
  have hj' : j ≤ 2*J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  by_cases hle : h+j ≤ L
  · rw [ite_eq_left hle, sub_self, norm_zero]; positivity
  rw [ite_eq_right hle, sub_zero]
  exact (hb h j hj').trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr hr' (by omega)) hA)

end Q484.Signed
