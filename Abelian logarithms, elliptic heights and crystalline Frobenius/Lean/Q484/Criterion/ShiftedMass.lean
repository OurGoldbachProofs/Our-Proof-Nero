import Q484.Readout.HomogenizeRadix

namespace Q484.Criterion
open Polynomial Finset Q484.Readout

noncomputable def shiftMass (p : ℂ[X]) : ℝ :=
  ∑ i ∈ p.support, ‖(p.coeff i)‖

theorem shiftMass_nonneg (p : ℂ[X]) : 0 ≤ shiftMass p :=
  sum_nonneg fun _ _ => norm_nonneg _
theorem shiftMass_partial (p : ℂ[X]) (s : Finset ℕ) :
    (∑ i ∈ s, ‖(p.coeff i)‖) ≤ shiftMass p := by
  unfold shiftMass
  have he : (∑ i ∈ s ∩ p.support, ‖(p.coeff i)‖) =
      ∑ i ∈ s, ‖(p.coeff i)‖ := by
    refine sum_subset inter_subset_left ?_
    intro i hi hn
    have hz : p.coeff i = 0 := by
      by_contra h
      exact hn (mem_inter.mpr ⟨hi, mem_support_iff.mpr h⟩)
    simp [hz]
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => norm_nonneg _

theorem shiftMass_sum {ι : Type*} (s : Finset ι) (p : ι → ℂ[X]) :
    shiftMass (∑ i ∈ s, p i) ≤ ∑ i ∈ s, shiftMass (p i) := by
  let t := (∑ i ∈ s, p i).support
  calc
    _ ≤ ∑ k ∈ t, ∑ i ∈ s, ‖((p i).coeff k)‖ := by
      unfold shiftMass
      refine sum_le_sum fun k _ => ?_
      change ‖(Polynomial.lcoeff ℂ k (∑ i ∈ s, p i))‖ ≤ _
      rw [map_sum]
      exact norm_sum_le _ _
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => shiftMass_partial _ _

theorem shiftMass_term (a : ℂ) (n : ℕ) :
    shiftMass (C a * X ^ n) ≤ ‖a‖ := by
  unfold shiftMass
  rw [sum_eq_single n]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hn
    have hz : (C a * X ^ n).coeff n = 0 := by
      by_contra h
      exact hn (mem_support_iff.mpr h)
    simp [hz]

theorem shiftMass_mul (p q : ℂ[X]) :
    shiftMass (p * q) ≤ shiftMass p * shiftMass q := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow, q.as_sum_support_C_mul_X_pow,
    sum_mul]
  conv_rhs => unfold shiftMass
  rw [sum_mul]
  refine (shiftMass_sum _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_sum, mul_sum]
  refine (shiftMass_sum _ _).trans (sum_le_sum fun j _ => ?_)
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add, ← norm_mul]
  exact shiftMass_term _ _

theorem shiftMass_one : shiftMass 1 ≤ 1 := by
  simpa using shiftMass_term 1 0

private theorem shiftMass_pow (p : ℂ[X]) (n : ℕ) :
    shiftMass (p ^ n) ≤ (shiftMass p) ^ n := by
  induction n with
  | zero => simpa using shiftMass_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (shiftMass_mul _ _).trans (mul_le_mul_of_nonneg_right ih (shiftMass_nonneg _))

private theorem shiftMass_prod {ι : Type*} (s : Finset ι) (p : ι → ℂ[X]) :
    shiftMass (∏ i ∈ s, p i) ≤ ∏ i ∈ s, shiftMass (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using shiftMass_one
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (shiftMass_mul _ _).trans (mul_le_mul_of_nonneg_left ih (shiftMass_nonneg _))

theorem shiftedNetwork_mass {σ : Type*} (P : MvPolynomial σ ℤ) (d r : ℕ)
    (digit : σ → ℂ[X]) {M : ℝ} (hP : P.totalDegree ≤ d)
    (hm : (∑ e ∈ P.support, |(P.coeff e : ℝ)|) ≤ M)
    (hd : ∀ i, (digit i).natDegree ≤ 2*r)
    (hc : ∀ i n, ‖(digit i).coeff n‖ ≤ 2) :
    (∑ n ∈ (shiftedNetwork P d r digit).support,
      ‖(shiftedNetwork P d r digit).coeff n‖) ≤ M * (2 * (2 * (r : ℝ) + 1)) ^ d := by
  classical
  let b : ℝ := 2 * (2 * (r : ℝ) + 1)
  have hb : 1 ≤ b := by unfold b; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hdigit (i : σ) : shiftMass (digit i) ≤ b := by
    have hsub : (digit i).support ⊆ range (2*r+1) := by
      intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_ne_zero
        (Polynomial.mem_support_iff.mp hn)).trans (hd i)))
    calc
      _ ≤ ∑ n ∈ range (2*r+1), ‖(digit i).coeff n‖ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
      _ ≤ ∑ _n ∈ range (2*r+1), (2 : ℝ) := sum_le_sum fun n _ => hc i n
      _ = b := by simp [b, mul_comm]
  change shiftMass (shiftedNetwork P d r digit) ≤ M * b ^ d
  unfold shiftedNetwork
  refine (shiftMass_sum _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hm (pow_nonneg (zero_le_one.trans hb) d)))
  rw [sum_mul]
  refine sum_le_sum fun e he => ?_
  have h : e.sum (fun _ m => m) ≤ d :=
    le_trans (Finset.le_sup (f := fun a : σ →₀ ℕ => a.sum (fun _ m => m)) he) hP
  refine (shiftMass_mul _ _).trans (mul_le_mul ?_ ?_ (shiftMass_nonneg _) (abs_nonneg _))
  · refine (shiftMass_term _ _).trans ?_
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  · unfold Finsupp.prod
    refine (shiftMass_prod _ _).trans ?_
    refine le_trans ?_ (pow_le_pow_right₀ hb h)
    unfold Finsupp.sum
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => shiftMass_nonneg _) ?_
    intro i _
    exact (shiftMass_pow _ _).trans (pow_le_pow_left₀ (shiftMass_nonneg _) (hdigit i) _)

end Q484.Criterion
