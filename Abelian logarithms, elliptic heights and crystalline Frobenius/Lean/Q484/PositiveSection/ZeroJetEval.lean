import Q484.Local.ChartPolynomial
import Q484.Local.CoefficientHeight
import Q484.Tensor.Joint

import Q484.Local.JetEnvelope
namespace Q484.PositiveSection
open Q484.Local
open NumberField MvPolynomial
variable {K I J : Type*} [Field K] [NumberField K] [Fintype I]

omit [NumberField K] [Fintype I] in
private theorem zeroJetEvalExp (v : AbsoluteValue K ℝ) (p : MvPolynomial I K) (x : I → K)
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

theorem zeroJetEval (P : J → MvPolynomial I K) (d : ℕ) (Hcoeff : ℝ)
    (hd : ∀ j, (P j).totalDegree ≤ d)
    (hc : jointEnvelope (K := K) (fun z => ∃ j a, (P j).coeff a = z) Hcoeff) :
    ∃ (f : FinitePlace K → ℝ) (a : InfinitePlace K → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ w, 0 ≤ a w) ∧ (∀ q, coefficientCost q f a ≤ Hcoeff) ∧
      ∀ x : I → K,
      (∀ Hpoint, jointEnvelope (K := K) (fun z => ∃ i, x i = z) Hpoint →
        jointEnvelope (K := K) (fun z => ∃ j, eval x (P j) = z)
          (Hcoeff + Hpoint * d + Real.log (((d : ℝ) + 1) ^ Fintype.card I))) ∧
      (∀ (v : FinitePlace K) (b : ℝ), 0 ≤ b → (∀ i, v (x i) ≤ Real.exp b) →
        ∀ j, v (eval x (P j)) ≤ Real.exp (f v + b * d)) ∧
      (∀ (ψ : K →+* ℂ) (b : ℝ), 0 ≤ b → (∀ i, ‖ψ (x i)‖ ≤ Real.exp b) →
        ∀ j, ‖ψ (eval x (P j))‖ ≤ Real.exp (a (InfinitePlace.mk ψ) + b * d +
          Real.log (((d : ℝ) + 1) ^ Fintype.card I))) := by
  classical
  obtain ⟨f,a,hf,ha,cf,ca,cc⟩ := hc
  refine ⟨f,a,hf,ha,cc,fun x => ⟨?_,?_,?_⟩⟩
  · intro Hpoint hx
    exact jetEnvelope P x _ d Hcoeff Hpoint hd ⟨f,a,hf,ha,cf,ca,cc⟩ hx (fun _ h => h)
  · intro v b hb hx j
    exact zeroJetEvalExp v.val (P j) x d (f v) b (hf v) hb hx (hd j)
      (.inl ⟨fun u w => map_add_le_max v u w, fun m _ => cf v _ ⟨j,m,rfl⟩⟩)
  · intro ψ b hb hx j
    let v := InfinitePlace.mk ψ
    let C := ((d : ℝ) + 1) ^ Fintype.card I
    have hC : 1 ≤ C := one_le_pow₀ (by simp)
    change v (eval x (P j)) ≤ Real.exp (a v + b * d + Real.log C)
    rw [add_right_comm (a v)]
    refine zeroJetEvalExp v.val (P j) x d (a v + Real.log C) b
      (add_nonneg (ha v) (Real.log_nonneg hC)) hb hx (hd j) (.inr ?_)
    have hcard : ((P j).support.card : ℝ) ≤ C := by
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

end Q484.PositiveSection
