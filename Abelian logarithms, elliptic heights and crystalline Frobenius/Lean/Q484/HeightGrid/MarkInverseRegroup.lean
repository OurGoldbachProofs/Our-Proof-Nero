import Q484.HeightGrid.StationPolynomialInverse
import Q484.HeightGrid.MarkWord

namespace Q484.HeightGrid
open MvPolynomial NumberField Filter
open scoped Topology Classical

variable {I J F K S T : Type} [Field F] [NormedField K]
variable {L : ℕ}

def xiOrder {n : ℕ} (w : Fin n → Fin (L+1)) : ℕ :=
  n+1 + ∑ j, (w j).val

noncomputable def xiRegroup (f : ∀ n : ℕ, (Fin n → Fin (L+1)) → K) (h : ℕ) :=
  ∑ n ∈ Finset.range h, ∑ w : Fin n → Fin (L+1), if xiOrder w = h then f n w else 0

theorem xiRegroup_partial (f : ∀ n : ℕ, (Fin n → Fin (L+1)) → K) (H : ℕ) :
    ∑ h ∈ Finset.range H, xiRegroup f h =
      ∑ n ∈ Finset.range H, ∑ w : Fin n → Fin (L+1), if xiOrder w < H then f n w else 0 := by
  unfold xiRegroup
  have he (h : ℕ) (hh : h ∈ Finset.range H) :
      (∑ n ∈ Finset.range h, ∑ w : Fin n → Fin (L+1), if xiOrder w = h then f n w else 0) =
      ∑ n ∈ Finset.range H, ∑ w : Fin n → Fin (L+1), if xiOrder w = h then f n w else 0 := by
    refine Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp hh).le) ?_
    intro n _ hn
    apply Finset.sum_eq_zero
    intro w _
    rw [if_neg]
    simp only [Finset.mem_range] at hn
    unfold xiOrder
    omega
  rw [Finset.sum_congr rfl he, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro w _
  simp

variable [IsUltrametricDist K]

theorem xiRegroup_norm (f : ∀ n : ℕ, (Fin n → Fin (L+1)) → K)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n w, ‖f n w‖ ≤ B * (1/2:ℝ)^(xiOrder w)) (h : ℕ) :
    ‖xiRegroup f h‖ ≤ B * (1/2:ℝ)^h := by
  unfold xiRegroup
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro n _
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro w _
  split
  · next hw => exact hw ▸ hf n w
  · rw [norm_zero]; positivity

theorem xiRegroup_hasSum [CompleteSpace K] (f : ∀ n : ℕ, (Fin n → Fin (L+1)) → K)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n w, ‖f n w‖ ≤ B * (1/2:ℝ)^(xiOrder w))
    {z : K} (hs : HasSum (fun n => ∑ w, f n w) z) :
    HasSum (xiRegroup f) z := by
  have conv : Summable (xiRegroup f) :=
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left B).of_norm_bounded
      (xiRegroup_norm f hB hf)
  have herr (H : ℕ) :
      ‖(∑ n ∈ Finset.range H, ∑ w, f n w) - ∑ h ∈ Finset.range H, xiRegroup f h‖ ≤
        B * (1/2:ℝ)^H := by
    rw [xiRegroup_partial, ← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro n _
    rw [← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro w _
    split
    · rw [sub_self, norm_zero]; positivity
    · next hw =>
        rw [sub_zero]
        exact (hf n w).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_gt hw)) hB)
  have hlim := le_of_tendsto_of_tendsto
    ((hs.tendsto_sum_nat.sub conv.hasSum.tendsto_sum_nat).norm)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul B) (Eventually.of_forall herr)
  rw [mul_zero] at hlim
  rw [sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hlim (norm_nonneg _)))]
  exact conv.hasSum

end Q484.HeightGrid
