import Q484.Tensor.Joint

namespace Q484.PositiveSection
open MvPolynomial
variable {I J V K : Type*} [Field K]

theorem movingNodeClear (p : MvPolynomial V K) (x : V → ℤ) (c : K)
    (hc : ∀ m, c * p.coeff m ∈ (integralClosure ℤ K).toSubring) :
    c * eval (fun v => (x v : K)) p ∈ (integralClosure ℤ K).toSubring := by
  classical
  rw [MvPolynomial.eval_eq, Finset.mul_sum]
  apply Subring.sum_mem
  intro m _
  rw [← mul_assoc]
  refine Subring.mul_mem _ (hc m) ?_
  apply Subring.prod_mem
  intro v _
  apply Subring.pow_mem
  simpa only [zsmul_eq_mul, mul_one] using
    (integralClosure ℤ K).toSubring.zsmul_mem (integralClosure ℤ K).toSubring.one_mem (x v)

theorem movingNode [Fintype V] (w : I → J → MvPolynomial V K) (x : V → ℤ)
    (den d : ℕ) (B R : ℝ) (hd : ∀ i j, (w i j).totalDegree ≤ d)
    (hden : ∀ i j m, (den : K) * (w i j).coeff m ∈ (integralClosure ℤ K).toSubring)
    (hB : 0 ≤ B) (hR : 1 ≤ R) (hx : ∀ v, |(x v : ℝ)| ≤ R)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j m, ‖ψ ((w i j).coeff m)‖ ≤ B) :
    let bound := ((d : ℝ) + 1) ^ Fintype.card V * (B * R ^ d)
    let y := fun i j => eval (fun v => (x v : K)) (w i j)
    (∀ i j, (den : K) * y i j ∈ (integralClosure ℤ K).toSubring) ∧
      0 ≤ bound ∧ ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (y i j)‖ ≤ bound := by
  classical
  intro bound y
  have hr : 0 ≤ R := zero_le_one.trans hR
  refine ⟨fun i j => movingNodeClear _ x _ (hden i j), by unfold bound; positivity, ?_⟩
  intro ψ i j
  unfold y bound
  rw [MvPolynomial.eval_eq, map_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (s := (w i j).support)
    (g := fun _ => B * R ^ d) ?_).trans ?_
  · intro m hm
    rw [map_mul, norm_mul, map_prod, norm_prod]
    refine mul_le_mul (hall ψ i j m) ?_ (by positivity) hB
    refine le_trans ?_ (pow_le_pow_right₀ hR ((le_totalDegree hm).trans (hd i j)))
    change _ ≤ R ^ (∑ v ∈ m.support, m v)
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
    intro v _
    rw [map_pow, norm_pow, map_intCast]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using hx v) _
  · rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Q484.Tensor.joint_support_card (w i j) (hd i j)

end Q484.PositiveSection
#print axioms Q484.PositiveSection.movingNode
