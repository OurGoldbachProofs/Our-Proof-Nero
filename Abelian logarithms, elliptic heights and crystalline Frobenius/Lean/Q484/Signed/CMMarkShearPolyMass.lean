import Q484.Signed.CMMarkShearMass
import Q484.Signed.CMMarkShearMap

namespace Q484.Signed
open Q484.Smooth Polynomial Finset
noncomputable section
variable {M α : Type*}

def cmShearPolyMass (p : Polynomial (MvPolynomial M ℂ)) : ℝ :=
  ∑ k ∈ p.support, simplexMass (p.coeff k)

theorem cmShearPolyMass_nonneg (p : Polynomial (MvPolynomial M ℂ)) :
    0 ≤ cmShearPolyMass p := sum_nonneg fun _ _ => simplexMass_nonneg _

theorem cmShearPolyMass_partial (p : Polynomial (MvPolynomial M ℂ)) (s : Finset ℕ) :
    (∑ k ∈ s, simplexMass (p.coeff k)) ≤ cmShearPolyMass p := by
  have h := sum_le_sum_of_subset_of_nonneg
    (show s ⊆ s ∪ p.support from subset_union_left)
    (f := fun k => simplexMass (p.coeff k)) (fun _ _ _ => simplexMass_nonneg _)
  refine h.trans (le_of_eq ?_)
  symm
  refine sum_subset subset_union_right ?_
  intro k _ hk
  have hz : p.coeff k = 0 := by
    by_contra hn
    exact hk (mem_support_iff.mpr hn)
  simp [hz, simplexMass]

theorem cmShearPolyMass_add (p q : Polynomial (MvPolynomial M ℂ)) :
    cmShearPolyMass (p+q) ≤ cmShearPolyMass p + cmShearPolyMass q := by
  unfold cmShearPolyMass
  simp only [coeff_add]
  refine (sum_le_sum fun k _ => simplexMass_add (p.coeff k) (q.coeff k)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (cmShearPolyMass_partial p _) (cmShearPolyMass_partial q _)

theorem cmShearPolyMass_sub (p q : Polynomial (MvPolynomial M ℂ)) :
    cmShearPolyMass (p-q) ≤ cmShearPolyMass p + cmShearPolyMass q := by
  unfold cmShearPolyMass
  simp only [coeff_sub]
  refine (sum_le_sum fun k _ => simplexMass_sub (p.coeff k) (q.coeff k)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (cmShearPolyMass_partial p _) (cmShearPolyMass_partial q _)

theorem cmShearPolyMass_sum (s : Finset α) (f : α → Polynomial (MvPolynomial M ℂ)) :
    cmShearPolyMass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cmShearPolyMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cmShearPolyMass]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (cmShearPolyMass_add _ _).trans (add_le_add le_rfl ih)

theorem cmShearPolyMass_term (a : MvPolynomial M ℂ) (n : ℕ) :
    cmShearPolyMass (C a * X^n) ≤ simplexMass a := by
  unfold cmShearPolyMass
  rw [sum_eq_single n]
  · simp
  · intro i _ hi
    simp [hi, simplexMass]
  · intro hn
    have hz : (C a * X^n).coeff n = 0 := by
      by_contra h
      exact hn (mem_support_iff.mpr h)
    simp [hz, simplexMass]

theorem cmShearPolyMass_C (a : MvPolynomial M ℂ) :
    cmShearPolyMass (C a) ≤ simplexMass a := by
  simpa using cmShearPolyMass_term a 0

theorem cmShearPolyMass_one :
    cmShearPolyMass (1 : Polynomial (MvPolynomial M ℂ)) ≤ 1 := by
  simpa using (cmShearPolyMass_C (1 : MvPolynomial M ℂ)).trans simplexMass_one

theorem cmShearPolyMass_X :
    cmShearPolyMass (X : Polynomial (MvPolynomial M ℂ)) ≤ 1 := by
  simpa using (cmShearPolyMass_term (1 : MvPolynomial M ℂ) 1).trans simplexMass_one

theorem cmShearPolyMass_mul (p q : Polynomial (MvPolynomial M ℂ)) :
    cmShearPolyMass (p*q) ≤ cmShearPolyMass p * cmShearPolyMass q := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow, q.as_sum_support_C_mul_X_pow, sum_mul]
  conv_rhs => unfold cmShearPolyMass
  rw [sum_mul]
  refine (cmShearPolyMass_sum _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_sum, mul_sum]
  refine (cmShearPolyMass_sum _ _).trans (sum_le_sum fun j _ => ?_)
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add]
  exact (cmShearPolyMass_term _ _).trans (simplexMass_mul _ _)

theorem cmShearPolyMass_pow (p : Polynomial (MvPolynomial M ℂ)) (n : ℕ) :
    cmShearPolyMass (p^n) ≤ cmShearPolyMass p ^ n := by
  induction n with
  | zero => simpa using cmShearPolyMass_one (M := M)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (cmShearPolyMass_mul _ _).trans (mul_le_mul_of_nonneg_right ih (cmShearPolyMass_nonneg _))

theorem cmShearPolyMass_prod (s : Finset α) (f : α → Polynomial (MvPolynomial M ℂ)) :
    cmShearPolyMass (∏ i ∈ s, f i) ≤ ∏ i ∈ s, cmShearPolyMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cmShearPolyMass_one (M := M)
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (cmShearPolyMass_mul _ _).trans (mul_le_mul_of_nonneg_left ih (cmShearPolyMass_nonneg _))

theorem cmShearPolyMass_coeff (p : Polynomial (MvPolynomial M ℂ)) (k : ℕ) (d : M →₀ ℕ) :
    ‖(p.coeff k).coeff d‖ ≤ cmShearPolyMass p := by
  refine (cm_mark_shear_coeff _ _).trans ?_
  simpa using cmShearPolyMass_partial p {k}

theorem cm_shear_coeff_mass {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : ι → Polynomial (MvPolynomial ι ℂ)) (t u : ι → ℕ) (k : ℕ)
    {B : ℝ} {J : ℕ} (hB : 1 ≤ B) (hQ : ∀ i, cmShearPolyMass (Q i) ≤ B)
    (ht : ∑ i, t i ≤ J) :
    ‖cmShearCoeff Q t u k‖ ≤ B^J := by
  unfold cmShearCoeff
  refine (cmShearPolyMass_coeff _ _ _).trans ((cmShearPolyMass_prod _ _).trans ?_)
  refine le_trans ?_ (pow_le_pow_right₀ hB ht)
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i _ => cmShearPolyMass_nonneg _)
    (fun i _ => (cmShearPolyMass_pow _ _).trans
      (pow_le_pow_left₀ (cmShearPolyMass_nonneg _) (hQ i) _))

end
end Q484.Signed
