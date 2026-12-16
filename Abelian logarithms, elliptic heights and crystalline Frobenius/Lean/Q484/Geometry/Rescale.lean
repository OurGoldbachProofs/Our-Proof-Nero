import Mathlib

namespace Q484.Geometry
open Filter Topology

variable {K V : Type*} [NontriviallyNormedField K] [NormedAddCommGroup V]
  [NormedSpace K V] [CompleteSpace V] [IsUltrametricDist V]

theorem rescale_limit (a : K) (ha : 0 < ‖a‖) (hsmall : ‖a‖ < 1)
    (x : ℕ → V) (C r : ℝ) (hC : 0 ≤ C)
    (hx : ∀ n, ‖x n‖ ≤ ‖a‖^n * r)
    (he : ∀ n, ‖x (n+1) - a • x n‖ ≤ C * ‖x n‖^2) :
    ∃ v : V, Tendsto (fun n : ℕ => (a^n)⁻¹ • x n) atTop (𝓝 v) ∧
      ‖v - x 0‖ ≤ C*r^2 / ‖a‖ := by
  let y := fun n : ℕ => (a^n)⁻¹ • x n
  let B := C*r^2 / ‖a‖
  have hB : 0 ≤ B := by unfold B; positivity
  have hne : a ≠ 0 := norm_pos_iff.mp ha
  have step (n : ℕ) : dist (y (n+1)) (y n) ≤ ‖a‖^n * B := by
    have hcoef : (a^(n+1))⁻¹ * a = (a^n)⁻¹ := by
      rw [pow_succ, mul_inv_rev, mul_comm (a⁻¹), mul_assoc, inv_mul_cancel₀ hne, mul_one]
    have hd : y (n+1) - y n = (a^(n+1))⁻¹ • (x (n+1) - a • x n) := by
      rw [smul_sub, smul_smul, hcoef]
    rw [dist_eq_norm, hd, norm_smul, norm_inv, norm_pow]
    calc
      _ ≤ (‖a‖^(n+1))⁻¹ * (C * (‖a‖^n * r)^2) := by
        exact mul_le_mul_of_nonneg_left ((he n).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx n) 2) hC))
          (by positivity)
      _ = ‖a‖^n * B := by
        unfold B
        rw [pow_succ]
        field_simp
  have tail (n m : ℕ) (hm : n ≤ m) : dist (y m) (y n) ≤ ‖a‖^n * B := by
    induction m, hm using Nat.le_induction with
    | base => rw [dist_self]; positivity
    | succ m hm ih =>
      apply (IsUltrametricDist.dist_triangle_max (y (m+1)) (y m) (y n)).trans
      exact max_le ((step m).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one ha.le hsmall.le hm) hB)) ih
  have ht : Tendsto (fun n : ℕ => ‖a‖^n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le hsmall).mul_const B
  have hcy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨n, fun i hi j hj => ?_⟩
    apply lt_of_le_of_lt (IsUltrametricDist.dist_triangle_max (y i) (y n) (y j))
    rw [dist_comm (y n) (y j)]
    exact lt_of_le_of_lt (max_le (tail n i hi) (tail n j hj)) hn
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcy
  refine ⟨v, hv, ?_⟩
  have hdist : dist v (y 0) ≤ B := by
    apply le_of_tendsto (hv.dist tendsto_const_nhds)
    exact Eventually.of_forall fun m => by simpa using tail 0 m (Nat.zero_le m)
  simpa [dist_eq_norm, y, B] using hdist

end Q484.Geometry
