import Mathlib

namespace Q484.Tensor
open MvPolynomial Finset

variable {K L I : Type*} [Field K] [NormedField L] [Fintype I] [DecidableEq I]

private theorem joint_int_le (ultra : ∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (z : ℤ) : ‖(z : L)‖ ≤ 1 := by
  have nat : ∀ n : ℕ, ‖(n : L)‖ ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (ultra _ _).trans (max_le ih (le_of_eq norm_one))
  cases z with
  | ofNat n => simpa using nat n
  | negSucc n => simpa only [Int.cast_negSucc, norm_neg, Nat.cast_succ] using nat (n+1)

private theorem joint_sum_le {A : Type*} (s : Finset A) (f : A → L)
    (ultra : ∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ a ∈ s, ‖f a‖ ≤ C) : ‖∑ a ∈ s, f a‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (ultra _ _).trans (max_le (hf a (mem_insert_self _ _))
      (ih fun b hb => hf b (mem_insert_of_mem hb)))

omit [DecidableEq I] in
/-- At a finite place a common bound works for all integer nodes and entries. -/
theorem sample_joint_finite (v : K →+* L)
    (ultra : ∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (p : MvPolynomial I K) (x : I → ℤ) {C : ℝ} (hc : 0 ≤ C)
    (hp : ∀ m ∈ p.support, ‖v (p.coeff m)‖ ≤ C) :
    ‖v (eval (fun i => (x i : K)) p)‖ ≤ C := by
  simp only [MvPolynomial.eval_eq', map_sum, map_mul, map_prod, map_pow, map_intCast]
  refine joint_sum_le _ _ ultra hc ?_
  intro m hm
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hp m hm)
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (joint_int_le ultra _)

theorem joint_support_card (p : MvPolynomial I K) {d : ℕ} (hd : p.totalDegree ≤ d) :
    p.support.card ≤ (d + 1) ^ Fintype.card I := by
  let encode : p.support → I → Fin (d + 1) := fun m i =>
    ⟨m.val i, Nat.lt_succ_of_le ((monomial_le_degreeOf i m.property).trans
      ((degreeOf_le_totalDegree p i).trans hd))⟩
  have inj : Function.Injective encode := by
    intro a b h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  simpa using Fintype.card_le_of_injective encode inj

private theorem joint_int_arch (z : ℤ) : ‖(z : L)‖ ≤ |(z : ℝ)| := by
  have nat : ∀ n : ℕ, ‖(n : L)‖ ≤ (n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      exact (norm_add_le _ _).trans (add_le_add ih (le_of_eq norm_one))
  cases z with
  | ofNat n => simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using nat n
  | negSucc n =>
    rw [Int.cast_negSucc, Int.cast_negSucc, norm_neg, abs_neg, abs_of_nonneg (by positivity)]
    simpa only [Nat.cast_succ] using nat (n+1)

/-- Lines 328–338. Archimedean cost is uniform over the entire grid. -/
theorem sample_joint_arch (v : K →+* L) (p : MvPolynomial I K) (x : I → ℤ)
    {C B : ℝ} (hc : 0 ≤ C) (hb : 1 ≤ B) (hx : ∀ i, |(x i : ℝ)| ≤ B)
    (hp : ∀ m ∈ p.support, ‖v (p.coeff m)‖ ≤ C)
    {d : ℕ} (hd : p.totalDegree ≤ d) :
    ‖v (eval (fun i => (x i : K)) p)‖ ≤
      ((d : ℝ) + 1) ^ Fintype.card I * (C * (B ^ d) ^ Fintype.card I) := by
  have hb0 : 0 ≤ B := zero_le_one.trans hb
  simp only [MvPolynomial.eval_eq', map_sum, map_mul, map_prod, map_pow, map_intCast]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ p.support, C * (B ^ d) ^ Fintype.card I := by
      apply sum_le_sum
      intro m hm
      rw [norm_mul, norm_prod]
      refine mul_le_mul (hp m hm) ?_ (by positivity) hc
      rw [← card_univ, ← prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro i _
      rw [norm_pow]
      have hi : ‖(x i : L)‖ ≤ B := (joint_int_arch _).trans (hx i)
      exact (pow_le_pow_left₀ (norm_nonneg _) hi _).trans
        (pow_le_pow_right₀ hb ((monomial_le_degreeOf i hm).trans
          ((degreeOf_le_totalDegree p i).trans hd)))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast joint_support_card p hd

/-- Aggregate uniform local majorants after taking suprema over entries
and nodes. The finite sum ranges over the common denominator support. -/
theorem sample_joint_log {V : Type*} (s : Finset V) (weight c y : V → ℝ)
    (hw : ∀ v ∈ s, 0 ≤ weight v) (hy : ∀ v ∈ s, y v ≤ c v)
    {A Y F : ℝ} (ha : 1 ≤ A) (hf : 1 ≤ F) (h : Y ≤ A * F) :
    Real.log (max 1 Y) + ∑ v ∈ s, weight v * Real.log (max 1 (y v)) ≤
    Real.log A + (∑ v ∈ s, weight v * Real.log (max 1 (c v))) + Real.log F := by
  have ha' : 0 < A := lt_of_lt_of_le zero_lt_one ha
  have hf' : 0 < F := lt_of_lt_of_le zero_lt_one hf
  have hlog := Real.log_le_log (lt_max_of_lt_left (show (0 : ℝ) < 1 by norm_num))
    (max_le (one_le_mul_of_one_le_of_one_le ha hf) h)
  rw [Real.log_mul ha'.ne' hf'.ne'] at hlog
  rw [add_right_comm (Real.log A)]
  refine add_le_add hlog (sum_le_sum ?_)
  intro v hv
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (lt_max_of_lt_left zero_lt_one) (max_le_max le_rfl (hy v hv))) (hw v hv)

end Q484.Tensor
