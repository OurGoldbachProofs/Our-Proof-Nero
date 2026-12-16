import Q484.Local.ChartPolynomial
import Q484.Local.CoefficientHeight
import Q484.Tensor.Joint

namespace Q484.AddChange
open Q484.Local
open NumberField MvPolynomial
variable {K I J : Type*} [Field K] [NumberField K] [Fintype I]

omit [NumberField K] [Fintype I] in
private theorem parameterEval (v : AbsoluteValue K ℝ) (p : MvPolynomial I K) (x : I → K)
    (d : ℕ) (c b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hx : ∀ i, v (x i) ≤ Real.exp b) (hd : p.totalDegree ≤ d)
    (h : ((∀ u w, v (u + w) ≤ max (v u) (v w)) ∧
       ∀ a ∈ p.support, v (p.coeff a) ≤ Real.exp c) ∨
       (∑ a ∈ p.support, v (p.coeff a)) ≤ Real.exp c) :
    v (eval x p) ≤ Real.exp (c + b * d) := by
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have exp2 (y : ℝ) : (2 : ℝ) ^ (y / Real.log 2) = Real.exp y := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ h2.ne']
  have H := chart_polynomial_bits v p x d (c / Real.log 2) (b / Real.log 2)
    (div_nonneg hc h2.le) (div_nonneg hb h2.le)
    (by rw [exp2]; exact hx) (fun a ha => (le_totalDegree ha).trans hd)
    (by rw [exp2]; exact h)
  rw [← exp2, add_div, mul_div_right_comm]
  exact H.2

/-- One envelope for all integral substitutions at once. The bound counts
the variables but neither the parameter box nor the index set. -/
theorem parametric {L V X : Type*} [Field L] [NumberField L] [Fintype V]
    (U : X → MvPolynomial V L) (D : ℕ) {family : L → Prop} {H B : ℝ}
    (hc : jointEnvelope family H) (hU : ∀ j a, family ((U j).coeff a))
    (hd : ∀ j, (U j).totalDegree ≤ D) (hb : 1 ≤ B) :
    jointEnvelope (K := L) (fun z => ∃ j, ∃ v : V → ℤ, (∀ t, |(v t : ℝ)| ≤ B) ∧
      eval (fun t => (v t : L)) (U j) = z)
      (H + Real.log B * D + Real.log (((D : ℝ) + 1) ^ Fintype.card V)) := by
  classical
  obtain ⟨f,a,hf,ha,cf,ca,cc⟩ := hc
  let C := ((D : ℝ) + 1) ^ Fintype.card V
  have hC : 1 ≤ C := one_le_pow₀ (by simp)
  have hlog := Real.log_nonneg hC
  have hB := Real.log_nonneg hb
  refine ⟨f, fun w => a w + (Real.log B * D + Real.log C), hf,
    fun w => add_nonneg (ha w) (add_nonneg (mul_nonneg hB (by positivity)) hlog), ?_, ?_, ?_⟩
  · rintro w _ ⟨j,v,_,rfl⟩
    have hna : IsNonarchimedean w := fun x y => map_add_le_max w x y
    have hi : ∀ z : ℤ, w (z : L) ≤ 1 := by
      intro z
      exact hna.apply_intCast_le_one (by simp) (map_one w) (fun x => w.val.map_neg x)
    have hh := parameterEval w.val (U j) (fun t => (v t : L)) D (f w) 0 (hf w) le_rfl
      (fun t => by rw [Real.exp_zero]; exact hi (v t)) (hd j)
      (.inl ⟨fun x y => map_add_le_max w x y, fun m _ => cf w _ (hU j m)⟩)
    rw [zero_mul, add_zero] at hh
    exact hh
  · rintro w _ ⟨j,v,hv,rfl⟩
    rw [InfinitePlace.norm_embedding_eq]
    change w.val (eval (fun t => (v t : L)) (U j)) ≤
      Real.exp (a w + (Real.log B * D + Real.log C))
    rw [← add_assoc, add_right_comm (a w)]
    refine parameterEval w.val (U j) _ D (a w + Real.log C) (Real.log B)
      (add_nonneg (ha w) hlog) hB ?_ (hd j) (.inr ?_)
    · intro t
      rw [Real.exp_log (zero_lt_one.trans_le hb)]
      change w (v t : L) ≤ B
      rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]
      exact hv t
    · have hcard : ((U j).support.card : ℝ) ≤ C := by
        unfold C
        exact_mod_cast Q484.Tensor.joint_support_card (U j) (hd j)
      have hterm (m : V →₀ ℕ) : w.val ((U j).coeff m) ≤ Real.exp (a w) := by
        have hh := ca w _ (hU j m)
        rw [InfinitePlace.norm_embedding_eq] at hh
        exact hh
      refine (Finset.sum_le_sum (s := (U j).support) (fun m _ => hterm m)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, Real.exp_log (zero_lt_one.trans_le hC),
        mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  · intro s
    have hcost : coefficientCost s f (fun w => a w + (Real.log B * D + Real.log C)) =
        coefficientCost s f a + (Real.log B * D + Real.log C) := by
      simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        infinite_weight_normalized, one_mul, add_assoc]
    rw [hcost, add_assoc H]
    exact add_le_add (cc s) le_rfl

end Q484.AddChange
