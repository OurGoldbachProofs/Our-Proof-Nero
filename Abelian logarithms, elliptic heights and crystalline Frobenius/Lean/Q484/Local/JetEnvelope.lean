import Q484.Local.ChartPolynomial
import Q484.Local.CoefficientHeight
import Q484.Tensor.Joint

namespace Q484.Local
open NumberField MvPolynomial
variable {K I J : Type*} [Field K] [NumberField K] [Fintype I]

omit [NumberField K] [Fintype I] in
private theorem jetEval (v : AbsoluteValue K ℝ) (p : MvPolynomial I K) (x : I → K)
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

/-- One common height bound for an arbitrary family of jet coefficients
evaluated at a single row. Only the number of chart variables enters
the support estimate, independently of the number of frequencies. -/
theorem jetEnvelope (P : J → MvPolynomial I K) (x : I → K) (family : K → Prop)
    (d : ℕ) (Hcoeff Hpoint : ℝ) (hd : ∀ j, (P j).totalDegree ≤ d)
    (hc : jointEnvelope (K := K) (fun z => ∃ j a, (P j).coeff a = z) Hcoeff)
    (hx : jointEnvelope (K := K) (fun z => ∃ i, x i = z) Hpoint)
    (he : ∀ z, family z → ∃ j, eval x (P j) = z) :
    jointEnvelope family (Hcoeff + Hpoint * d + Real.log (((d : ℝ) + 1) ^ Fintype.card I)) := by
  classical
  obtain ⟨f,a,hf,ha,cf,ca,cc⟩ := hc
  obtain ⟨g,b,hg,hb,xf,xa,xc⟩ := hx
  let C := ((d : ℝ) + 1) ^ Fintype.card I
  have hC : 1 ≤ C := one_le_pow₀ (by simp)
  have hlog := Real.log_nonneg hC
  refine ⟨fun v => f v + g v * d, fun v => a v + b v * d + Real.log C,
    fun v => add_nonneg (hf v) (mul_nonneg (hg v) (by positivity)),
    fun v => add_nonneg (add_nonneg (ha v) (mul_nonneg (hb v) (by positivity))) hlog, ?_, ?_, ?_⟩
  · intro v z hz
    obtain ⟨j,rfl⟩ := he z hz
    exact jetEval v.val (P j) x d (f v) (g v) (hf v) (hg v)
      (fun i => xf v _ ⟨i,rfl⟩) (hd j)
      (.inl ⟨fun u w => map_add_le_max v u w, fun m _ => cf v _ ⟨j,m,rfl⟩⟩)
  · intro v z hz
    obtain ⟨j,rfl⟩ := he z hz
    rw [InfinitePlace.norm_embedding_eq]
    change v (eval x (P j)) ≤ Real.exp (a v + b v * d + Real.log C)
    rw [add_right_comm (a v)]
    refine jetEval v.val (P j) x d (a v + Real.log C) (b v)
      (add_nonneg (ha v) hlog) (hb v) ?_ (hd j) (.inr ?_)
    · intro i
      have hh := xa v _ ⟨i,rfl⟩
      rw [InfinitePlace.norm_embedding_eq] at hh
      exact hh
    · have hcard : ((P j).support.card : ℝ) ≤ C := by
        unfold C
        exact_mod_cast Q484.Tensor.joint_support_card (P j) (hd j)
      have hterm (m : I →₀ ℕ) : v.val ((P j).coeff m) ≤ Real.exp (a v) := by
        have hh := ca v _ ⟨j,m,rfl⟩
        rw [InfinitePlace.norm_embedding_eq] at hh
        exact hh
      refine (Finset.sum_le_sum (s := (P j).support) (fun m _ => hterm m)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, Real.exp_log (zero_lt_one.trans_le hC),
        mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  · intro s
    have hcost : coefficientCost s (fun v => f v + g v * d)
        (fun v => a v + b v * d + Real.log C) =
        coefficientCost s f a + coefficientCost s g b * d + Real.log C := by
      have hscale : coefficientCost s (fun v => g v * d) (fun v => b v * d) =
          coefficientCost s g b * d := by
        simp only [coefficientCost, add_mul, Finset.sum_mul, div_mul_eq_mul_div, mul_assoc]
      rw [← hscale, ← coefficientCost_add]
      simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        infinite_weight_normalized, one_mul, add_assoc]
    rw [hcost]
    exact add_le_add (add_le_add (cc s) (mul_le_mul_of_nonneg_right (xc s) (by positivity))) le_rfl

end Q484.Local


