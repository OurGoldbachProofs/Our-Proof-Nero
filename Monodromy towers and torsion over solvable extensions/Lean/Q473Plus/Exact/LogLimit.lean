import Q473Plus.Cad.MatrixLog

namespace Q473Plus.Exact
open Filter Topology NormedSpace
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

theorem padicExpPower {x : A}
    (hx : x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius) (n : ℕ) :
    exp ((n : ℚ_[p]) • x) = exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have mem : (n : ℚ_[p]) • x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius := by
      rw [Metric.mem_eball,edist_dist,dist_zero_right] at hx ⊢
      have bound : ‖(n : ℚ_[p])‖ ≤ 1 := by
        rw [← PadicInt.coe_natCast]
        exact (n : ℤ_[p]).property
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hx
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) bound
    rw [Nat.cast_succ,add_smul,one_smul,
      exp_add_of_commute_of_mem_ball ((Commute.refl x).smul_left (n : ℚ_[p])) mem hx,
      ih,pow_succ]

theorem padicLogLimit {x : A}
    (hx : x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius) :
    Tendsto (fun n : ℕ => ((p : ℚ_[p])^n)⁻¹ • (exp x ^ (p^n) - 1)) atTop (𝓝 x) := by
  have hr : 0 < (expSeries ℚ_[p] A).radius :=
    lt_of_le_of_lt bot_le (Metric.mem_eball.mp hx)
  have h := ((Q473Plus.Cad.exp_strict hr).hasFDerivAt.hasLineDerivAt x).tendsto_slope_zero
  have ht : Tendsto (fun n : ℕ => (p : ℚ_[p])^n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      Padic.norm_p_lt_one,Eventually.of_forall fun n => ?_⟩
    exact pow_ne_zero _ (show (p : ℚ_[p]) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  apply (h.comp ht).congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply,zero_add,exp_zero,← padicExpPower hx,Nat.cast_pow]

end Q473Plus.Exact
