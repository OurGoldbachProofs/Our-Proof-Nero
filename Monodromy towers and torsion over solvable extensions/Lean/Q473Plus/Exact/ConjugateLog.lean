import Q473Plus.Exact.LogLimit

namespace Q473Plus.Exact
open Filter Topology NormedSpace
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

theorem log_intertwine {x y a : A}
    (hx : x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (hy : y ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (ha : a * exp x = exp y * a) : a * x = y * a := by
  have hp (n : ℕ) : a * exp x ^ n = exp y ^ n * a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc,ha,mul_assoc]
  apply tendsto_nhds_unique ((padicLogLimit hx).const_mul a)
  apply ((padicLogLimit hy).mul_const a).congr'
  exact Eventually.of_forall fun n => by
    simp only [smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,one_mul,mul_one,hp]

theorem log_bracket_mem [FiniteDimensional ℚ_[p] A] (S : Submodule ℚ_[p] A)
    {x y : A} (hx : x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (hy : y ∈ S) (stable : ∀ n : ℕ, exp x ^ n * y * exp (-x) ^ n ∈ S) :
    x * y - y * x ∈ S := by
  have hn : -x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius := by
    simpa only [Metric.mem_eball,edist_dist,dist_zero_right,norm_neg] using hx
  have hp (n : ℕ) : exp x ^ n * exp (-x) ^ n = 1 := by
    have hi : exp x * exp (-x) = 1 := by
      rw [← exp_add_of_commute_of_mem_ball (Commute.refl x).neg_right hx hn,
        add_neg_cancel,exp_zero]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ' (exp (-x)),mul_assoc,← mul_assoc (exp x),hi,one_mul,ih]
  have hr : 0 < (expSeries ℚ_[p] A).radius :=
    lt_of_le_of_lt bot_le (Metric.mem_eball.mp hx)
  have ht : Tendsto (fun n : ℕ => exp (-x) ^ (p^n)) atTop (𝓝 (1 : A)) := by
    have h := (Q473Plus.Cad.exp_strict hr).continuousAt.tendsto
    have t : Tendsto (fun n : ℕ => (p : ℚ_[p])^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
    have u := t.smul_const (-x)
    rw [zero_smul] at u
    simpa only [Function.comp_def,exp_zero,← padicExpPower hn,Nat.cast_pow] using h.comp u
  have l := (((padicLogLimit hx).mul_const y).sub ((padicLogLimit hx).const_mul y)).mul ht
  rw [mul_one] at l
  apply S.closed_of_finiteDimensional.mem_of_tendsto l
  refine Eventually.of_forall fun n => ?_
  simp only [smul_mul_assoc,mul_smul_comm,← smul_sub]
  rw [sub_mul _ 1 y,mul_sub y _ 1,mul_one,one_mul,sub_sub_sub_cancel_right,
    sub_mul,mul_assoc y,hp,mul_one]
  exact S.smul_mem _ (S.sub_mem (stable _) hy)

end Q473Plus.Exact
