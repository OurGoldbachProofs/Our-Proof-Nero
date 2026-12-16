import Q484.PositiveSection.ZeroJetEval

namespace Q484.PositiveSection
open Q484.Local NumberField MvPolynomial

variable {F I J T : Type*} [Field F] [NumberField F]

private theorem zeroJetFiniteSum {A : Type*} (v : FinitePlace F) (s : Finset A) (f : A → F)
    {B : ℝ} (hb : 0 ≤ B) (hf : ∀ i, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (map_add_le_max v _ _).trans (max_le (hf i) ih)

set_option maxHeartbeats 1800000 in
theorem zeroJetJointConvolution [Fintype I] [Fintype J]
    (W : T → J → MvPolynomial I F) (P : T → J → MvPolynomial I F) (d e : ℕ) (H G : ℝ)
    (hd : ∀ t j, (W t j).totalDegree ≤ d) (he : ∀ t j, (P t j).totalDegree ≤ e)
    (hW : jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) H)
    (hP : jointEnvelope (K := F) (fun z => ∃ t j a, (P t j).coeff a = z) G) :
    (∀ t, (∑ j, W t j * P t j).totalDegree ≤ d + e) ∧
    jointEnvelope (K := F) (fun z => ∃ t a, (∑ j, W t j * P t j).coeff a = z)
      (H + G + Real.log (((Fintype.card J : ℝ) + 1) * ((d : ℝ) + 1) ^ Fintype.card I)) := by
  classical
  constructor
  · intro t
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro j _
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hd t j) (he t j))
  obtain ⟨f,a,hf,ha,wf,wa,wc⟩ := hW
  obtain ⟨g,b,hg,hb,pf,pa,pc⟩ := hP
  let M := ((d : ℝ) + 1) ^ Fintype.card I
  let L := ((Fintype.card J : ℝ) + 1) * M
  have hm : 1 ≤ M := one_le_pow₀ (by simp)
  have hl : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by simp) hm
  refine ⟨fun v => f v + g v, fun v => a v + b v + Real.log L,
    fun v => add_nonneg (hf v) (hg v),
    fun v => add_nonneg (add_nonneg (ha v) (hb v)) (Real.log_nonneg hl), ?_, ?_, ?_⟩
  · rintro v _ ⟨t,m,rfl⟩
    rw [coeff_sum]
    refine zeroJetFiniteSum v _ _ (Real.exp_pos _).le ?_
    intro j
    conv_lhs => rw [MvPolynomial.as_sum (W t j), Finset.sum_mul, coeff_sum]
    refine zeroJetFiniteSum v _ _ (Real.exp_pos _).le ?_
    intro n
    rw [coeff_monomial_mul']
    split
    · rw [map_mul, Real.exp_add]
      exact mul_le_mul (wf v _ ⟨t,j,n,rfl⟩) (pf v _ ⟨t,j,_,rfl⟩)
        (NonnegHomClass.apply_nonneg v _) (Real.exp_pos _).le
    · rw [map_zero]
      exact (Real.exp_pos _).le
  · rintro v _ ⟨t,m,rfl⟩
    rw [coeff_sum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have step (j : J) : ‖v.embedding ((W t j * P t j).coeff m)‖ ≤
        M * Real.exp (a v + b v) := by
      conv_lhs => rw [MvPolynomial.as_sum (W t j), Finset.sum_mul, coeff_sum, map_sum]
      refine (norm_sum_le _ _).trans ?_
      have hc : ((W t j).support.card : ℝ) ≤ M := by
        unfold M
        exact_mod_cast Q484.Tensor.joint_support_card (W t j) (hd t j)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum ?_
      intro n _
      rw [coeff_monomial_mul']
      split
      · rw [map_mul, norm_mul, Real.exp_add]
        exact mul_le_mul (wa v _ ⟨t,j,n,rfl⟩) (pa v _ ⟨t,j,_,rfl⟩)
          (norm_nonneg _) (Real.exp_pos _).le
      · rw [map_zero, norm_zero]
        exact (Real.exp_pos _).le
    refine (Finset.sum_le_sum (fun j _ => step j)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.exp_add (a v + b v) (Real.log L),
      Real.exp_log (zero_lt_one.trans_le hl), mul_comm (Real.exp _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hm))
      (Real.exp_pos _).le
  · intro s
    have cost : coefficientCost s (fun v => f v + g v)
        (fun v => a v + b v + Real.log L) =
        coefficientCost s f a + coefficientCost s g b + Real.log L := by
      rw [← coefficientCost_add]
      simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        infinite_weight_normalized, one_mul, add_assoc]
    rw [cost]
    exact add_le_add (add_le_add (wc s) (pc s)) le_rfl

theorem zeroJetConvolution [Fintype I] [Fintype J]
    (W : T → J → MvPolynomial I F) (P : J → MvPolynomial I F) (d e : ℕ) (H G : ℝ)
    (hd : ∀ t j, (W t j).totalDegree ≤ d) (he : ∀ j, (P j).totalDegree ≤ e)
    (hW : jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) H)
    (hP : jointEnvelope (K := F) (fun z => ∃ j a, (P j).coeff a = z) G) :
    (∀ t, (∑ j, W t j * P j).totalDegree ≤ d + e) ∧
    jointEnvelope (K := F) (fun z => ∃ t a, (∑ j, W t j * P j).coeff a = z)
      (H + G + Real.log (((Fintype.card J : ℝ) + 1) * ((d : ℝ) + 1) ^ Fintype.card I)) := by
  obtain ⟨f,a,hf,ha,cf,ca,cc⟩ := hP
  apply zeroJetJointConvolution W (fun _ => P) d e H G hd (fun _ => he) hW
  refine ⟨f,a,hf,ha,?_,?_,cc⟩
  · rintro v _ ⟨_,j,m,rfl⟩
    exact cf v _ ⟨j,m,rfl⟩
  · rintro v _ ⟨_,j,m,rfl⟩
    exact ca v _ ⟨j,m,rfl⟩

end Q484.PositiveSection
