import Q484.Mixed.SeriesMonomial
import Q484.Local.ReceivingCorrection

namespace Q484.Mixed
open MvPolynomial
noncomputable section

variable {α V F L : Type} [Fintype α] [Field F]

def seriesPolynomial (R : MvPolynomial α F) (P : α → ℕ → MvPolynomial V F)
    (h : ℕ) : MvPolynomial V F :=
  ∑ d ∈ R.support, C (R.coeff d) * seriesMonomial d P h

theorem seriesPolynomial_degree (R : MvPolynomial α F) (P : α → ℕ → MvPolynomial V F)
    (hdeg : ∀ i h, (P i h).totalDegree ≤ h) (h : ℕ) :
    (seriesPolynomial R P h).totalDegree ≤ h := by
  unfold seriesPolynomial
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact seriesMonomial_degree d P hdeg h

private theorem polynomial_sum [NontriviallyNormedField L] [IsUltrametricDist L] {ι : Type*} (s : Finset ι) (f : ι → L) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf i (Finset.mem_insert_self _ _))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem seriesPolynomial_hasSum [NontriviallyNormedField L] [CompleteSpace L]
    [IsUltrametricDist L] (R : MvPolynomial α F) (P : α → ℕ → MvPolynomial V F)
    (σ : F →+* L) (v : V → L) (a : α → L) (H B : ℝ) (hH : 1 ≤ H) (hB : 0 ≤ B)
    (hc : ∀ d ∈ R.support, ‖σ (R.coeff d)‖ ≤ B)
    (hs : ∀ i, HasSum (fun h => eval v (MvPolynomial.map σ (P i h))) (a i))
    (hb : ∀ i h, ‖eval v (MvPolynomial.map σ (P i h))‖ ≤ H * (1/2 : ℝ)^h) :
    HasSum (fun h => eval v (MvPolynomial.map σ (seriesPolynomial R P h)))
      (eval a (MvPolynomial.map σ R)) ∧
    ∀ h, ‖eval v (MvPolynomial.map σ (seriesPolynomial R P h))‖ ≤
      B * H ^ R.totalDegree * (1/2 : ℝ)^h := by
  classical
  have hm := fun d => seriesMonomial_hasSum d P ((eval v).comp (MvPolynomial.map σ)) a H hs hb
  have h0 : 0 ≤ H := zero_le_one.trans hH
  constructor
  · have he : eval a (MvPolynomial.map σ R) =
        ∑ d ∈ R.support, σ (R.coeff d) * ∏ i, a i ^ d i := by
      conv_lhs => rw [MvPolynomial.as_sum R]
      simp only [map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun d _ => congrArg _ ?_
      exact Finsupp.prod_fintype d _ (by simp)
    rw [he]
    simpa only [seriesPolynomial,map_sum,map_mul,MvPolynomial.map_C,eval_C,
      RingHom.comp_apply] using hasSum_sum (s := R.support)
        (fun d _ => (hm d).1.mul_left (σ (R.coeff d)))
  · intro h
    simp only [seriesPolynomial,map_sum,map_mul,MvPolynomial.map_C,eval_C]
    apply polynomial_sum _ _ (by positivity)
    intro d hd
    rw [norm_mul,mul_assoc]
    have hle : d.degree ≤ R.totalDegree := le_totalDegree hd
    exact mul_le_mul (hc d hd) (((hm d).2 h).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH hle) (by positivity)))
      (norm_nonneg _) hB

end
end Q484.Mixed

