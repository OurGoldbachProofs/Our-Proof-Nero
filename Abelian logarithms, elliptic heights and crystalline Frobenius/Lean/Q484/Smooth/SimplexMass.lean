import Mathlib

noncomputable section
namespace Q484.Smooth
open MvPolynomial
variable {ι α : Type*}

def simplexMass (p : MvPolynomial ι ℂ) := ∑ d ∈ p.support, ‖p.coeff d‖

theorem simplexMass_nonneg (p : MvPolynomial ι ℂ) : 0 ≤ simplexMass p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem simplexMass_partial (p : MvPolynomial ι ℂ) (s : Finset (ι →₀ ℕ)) :
    (∑ d ∈ s, ‖p.coeff d‖) ≤ simplexMass p := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show s ⊆ s ∪ p.support from Finset.subset_union_left)
    (f := fun d => ‖p.coeff d‖) (fun _ _ _ => norm_nonneg _)
  refine h.trans (le_of_eq ?_)
  symm
  exact Finset.sum_subset Finset.subset_union_right fun d _ hd =>
    by rw [notMem_support_iff.mp hd, norm_zero]

theorem simplexMass_add (p q : MvPolynomial ι ℂ) :
    simplexMass (p+q) ≤ simplexMass p + simplexMass q := by
  unfold simplexMass at *
  change (∑ d ∈ (p + q).support, ‖p.coeff d + q.coeff d‖) ≤ _
  refine (Finset.sum_le_sum fun d _ => norm_add_le (p.coeff d) (q.coeff d)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (simplexMass_partial p _) (simplexMass_partial q _)

theorem simplexMass_sub (p q : MvPolynomial ι ℂ) :
    simplexMass (p-q) ≤ simplexMass p + simplexMass q := by
  unfold simplexMass
  simp only [coeff_sub]
  refine (Finset.sum_le_sum fun d _ => norm_sub_le (p.coeff d) (q.coeff d)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (simplexMass_partial p _) (simplexMass_partial q _)

theorem simplexMass_sum (s : Finset α) (f : α → MvPolynomial ι ℂ) :
    simplexMass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, simplexMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [simplexMass]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (simplexMass_add _ _).trans (add_le_add le_rfl ih)

theorem simplexMass_monomial (d : ι →₀ ℕ) (c : ℂ) :
    simplexMass (monomial d c) ≤ ‖c‖ := by
  classical
  unfold simplexMass
  rw [Finset.sum_eq_single d]
  · simp
  · intro b _ hb
    simp [coeff_monomial, hb, Ne.symm hb]
  · intro hd
    rw [notMem_support_iff.mp hd, norm_zero]

theorem simplexMass_C (c : ℂ) : simplexMass (C c : MvPolynomial ι ℂ) ≤ ‖c‖ :=
  simplexMass_monomial 0 c

theorem simplexMass_X (i : ι) : simplexMass (X i : MvPolynomial ι ℂ) ≤ 1 := by
  have h := simplexMass_monomial (Finsupp.single i 1) 1
  rw [norm_one] at h
  exact h

theorem simplexMass_mul (p q : MvPolynomial ι ℂ) :
    simplexMass (p*q) ≤ simplexMass p * simplexMass q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  refine (simplexMass_sum _ _).trans ?_
  conv_rhs => unfold simplexMass; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [monomial_mul_monomial, ← norm_mul]
  exact simplexMass_monomial _ _

theorem simplexMass_one : simplexMass (1 : MvPolynomial ι ℂ) ≤ 1 := by
  simpa using simplexMass_C (ι := ι) 1

theorem simplexMass_prod (s : Finset α) (f : α → MvPolynomial ι ℂ) :
    simplexMass (∏ i ∈ s, f i) ≤ ∏ i ∈ s, simplexMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using simplexMass_one (ι := ι)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (simplexMass_mul _ _).trans (mul_le_mul_of_nonneg_left ih (simplexMass_nonneg _))

theorem simplexMass_pow (p : MvPolynomial ι ℂ) (n : ℕ) :
    simplexMass (p^n) ≤ simplexMass p ^ n := by
  induction n with
  | zero => simpa using simplexMass_one (ι := ι)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (simplexMass_mul _ _).trans (mul_le_mul_of_nonneg_right ih (simplexMass_nonneg _))

end Q484.Smooth
