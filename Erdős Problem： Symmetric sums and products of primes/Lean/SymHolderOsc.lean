import Mathlib

namespace SymHolder

/-- Two midpoint inequalities contract the diameter of the range by 3/4. -/
theorem oscillation {Q : Type*} [PseudoMetricSpace Q] {A A₀ : Set Q} {b : Q → ℝ}
    {B r₀ : ℝ} (sub : A₀ ⊆ A) (bound : ∀ x ∈ A, |b x| ≤ B) (hr : 0 < r₀)
    (step : ∀ x ∈ A₀, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ u ∈ A ∩ Metric.ball x (r/4), ∀ v ∈ A ∩ Metric.ball x (r/4),
        ∃ w ∈ A ∩ Metric.ball x r, ∃ a ∈ A ∩ Metric.ball x r, ∃ c ∈ A ∩ Metric.ball x r,
          b w + b a ≤ 2 * b u ∧ b v + b c ≤ 2 * b w) :
    ∃ L : ℕ, ∀ x ∈ A₀, ∀ y ∈ A₀, ∀ s : ℕ,
      dist x y < ((2:ℝ)⁻¹)^((s+1)*L) → |b x-b y| < ((2:ℝ)⁻¹)^s := by
  have iter (x : Q) (hx : x ∈ A₀) (n : ℕ) :
      ∀ u ∈ A ∩ Metric.ball x (r₀ * (1/4:ℝ)^n),
      ∀ v ∈ A ∩ Metric.ball x (r₀ * (1/4:ℝ)^n),
        b v - b u ≤ (3/4:ℝ)^n * (2*|B| + 2) := by
    induction n with
    | zero =>
      intro u hu v hv
      rw [pow_zero, one_mul]
      linarith [(abs_le.mp (bound u hu.1)).1, (abs_le.mp (bound v hv.1)).2, le_abs_self B]
    | succ n ih =>
      rw [pow_succ, pow_succ, show r₀ * ((1/4:ℝ)^n * (1/4)) = r₀ * (1/4:ℝ)^n / 4 by ring]
      intro u hu v hv
      have small : r₀ * (1/4:ℝ)^n ≤ r₀ :=
        mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))
      obtain ⟨w,_,a,ha,c,hc,h₁,h₂⟩ := step x hx _ (by positivity) small u hu v hv
      have hv' : v ∈ A ∩ Metric.ball x (r₀ * (1/4:ℝ)^n) :=
        ⟨hv.1,Metric.ball_subset_ball (by linarith [show 0 < r₀ * (1/4:ℝ)^n by positivity]) hv.2⟩
      linarith only [h₁,h₂,ih a ha v hv',ih c hc v hv']
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (show 0 < (1:ℝ)/(2*|B|+2) by positivity) (show (3/4:ℝ) < 1 by norm_num)
  have hk' := (lt_div_iff₀ (by positivity : 0 < 2*|B|+2)).mp hk
  have half : (3/4:ℝ)^k ≤ (2:ℝ)⁻¹ := by
    nlinarith [show 0 ≤ (3/4:ℝ)^k * |B| by positivity]
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one hr (show (2:ℝ)⁻¹ < 1 by norm_num)
  refine ⟨2*k+j,?_⟩
  intro x hx y hy s close
  have near : y ∈ A ∩ Metric.ball x (r₀ * (1/4:ℝ)^((s+1)*k)) := by
    refine ⟨sub hy,Metric.mem_ball.mpr ?_⟩
    rw [dist_comm]
    apply close.trans_le
    rw [show (s+1)*(2*k+j) = (s+1)*j + 2*((s+1)*k) by ring,
      pow_add,pow_mul (2:ℝ)⁻¹ 2,show ((2:ℝ)⁻¹)^2 = (1/4:ℝ) by norm_num]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show j ≤ (s+1)*j by nlinarith)).trans hj.le
  have center : x ∈ A ∩ Metric.ball x (r₀ * (1/4:ℝ)^((s+1)*k)) :=
    ⟨sub hx,Metric.mem_ball_self (by positivity)⟩
  have strict : (3/4:ℝ)^((s+1)*k) * (2*|B|+2) < ((2:ℝ)⁻¹)^s := by
    rw [Nat.mul_comm, pow_mul, pow_succ, mul_assoc]
    exact lt_of_lt_of_le (mul_lt_of_lt_one_right (by positivity) hk')
      (pow_le_pow_left₀ (by positivity) half s)
  exact (abs_sub_le_iff.mpr ⟨iter x hx _ y near x center,iter x hx _ x center y near⟩).trans_lt strict

#print axioms oscillation
end SymHolder

