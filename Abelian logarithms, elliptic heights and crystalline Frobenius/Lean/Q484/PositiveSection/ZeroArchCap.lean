import Q484.PositiveSection.ZeroGridEval
namespace Q484.PositiveSection
open Q484.Local NumberField MvPolynomial

theorem zeroArchCap {F I J : Type*} [Field F] [NumberField F] [Fintype I]
    (P : J → MvPolynomial I F) (d : ℕ) (H A : ℝ)
    (hd : ∀ j, (P j).totalDegree ≤ d)
    (hp : ∀ (ψ : F →+* ℂ) j m, ‖ψ ((P j).coeff m)‖ ≤ Real.exp H)
    (hH : 0 ≤ H) (hA : 0 ≤ A)
    (w : InfinitePlace F) (x : I → F) (hx : ∀ i, ‖w.embedding (x i)‖ ≤ Real.exp A)
    (z : F) (hz : z = 0 ∨ ∃ j, eval x (P j) = z) :
    ‖w.embedding z‖ ≤ Real.exp (H + A * d + Real.log (((d:ℝ)+1)^Fintype.card I)) := by
  classical
  rcases hz with rfl | ⟨j,rfl⟩
  · rw [map_zero,norm_zero]; exact (Real.exp_pos _).le
  let C := ((d:ℝ)+1)^Fintype.card I
  have hC : 1 ≤ C := one_le_pow₀ (by simp)
  have hs : (∑ m ∈ (P j).support, w.val ((P j).coeff m)) ≤ Real.exp (H + Real.log C) := by
    have ht (m : I →₀ ℕ) : w.val ((P j).coeff m) ≤ Real.exp H := by
      have hh := hp w.embedding j m
      rw [InfinitePlace.norm_embedding_eq] at hh
      exact hh
    refine (Finset.sum_le_sum (s := (P j).support) (fun m _ => ht m)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,Real.exp_add,Real.exp_log (zero_lt_one.trans_le hC),
      mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    unfold C
    exact_mod_cast Q484.Tensor.joint_support_card (P j) (hd j)
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he (b : ℝ) : (2:ℝ)^(b / Real.log 2) = Real.exp b := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_div_cancel₀ _ h2.ne']
  have hh := chart_polynomial_bits w.val (P j) x d ((H + Real.log C)/Real.log 2) (A/Real.log 2)
    (div_nonneg (add_nonneg hH (Real.log_nonneg hC)) h2.le) (div_nonneg hA h2.le)
    (by intro i; rw [he]; have hi := hx i; rw [InfinitePlace.norm_embedding_eq] at hi; exact hi)
    (fun m hm => (le_totalDegree hm).trans (hd j)) (by rw [he]; exact .inr hs)
  rw [InfinitePlace.norm_embedding_eq,add_right_comm H,← he,add_div,mul_div_right_comm]
  exact hh.2

theorem zeroCostMin {F : Type*} [Field F] [NumberField F]
    (g : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ) (B : ℝ)
    (s : Finset (FinitePlace F)) :
    coefficientCost s g (fun w => min (a w) B) ≤ coefficientCost s g a := by
  unfold coefficientCost
  exact add_le_add le_rfl (Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))

#print axioms zeroArchCap
end Q484.PositiveSection

