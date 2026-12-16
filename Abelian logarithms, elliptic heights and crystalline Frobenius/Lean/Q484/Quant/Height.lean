import Mathlib

/-! Corollary 5.3. Clearing individual denominators and bounding every
coefficient of the product of the conjugates. The input B is the common
bound for individual denominators and complex absolute values. -/

noncomputable section
namespace Q484.Quant
open MvPolynomial
variable {ι K J : Type*} [Field K] [CharZero K]

theorem commonDenominator (f : MvPolynomial ι K) (B : ℝ) (hB : 0 ≤ B)
    (hd : ∀ m ∈ f.support, ∃ d : ℕ, d ≠ 0 ∧ (d : ℝ) ≤ B ∧
      IsIntegral ℤ ((d : K) * f.coeff m)) :
    ∃ D : ℕ, D ≠ 0 ∧ (D : ℝ) ≤ B ^ f.support.card ∧
      ∀ m, IsIntegral ℤ ((C (D : K) * f).coeff m) := by
  classical
  choose! d hd using hd
  refine ⟨∏ m ∈ f.support, d m, Finset.prod_ne_zero_iff.mpr
    (fun m hm => (hd m hm).1), ?_, ?_⟩
  · rw [Nat.cast_prod]
    simpa using Finset.prod_le_prod₀ (s := f.support) (f := fun m => (d m : ℝ))
      (g := fun _ => B) (fun m _ => Nat.cast_nonneg _) (fun m hm => (hd m hm).2.1)
  · intro m
    rw [coeff_C_mul]
    by_cases hm : m ∈ f.support
    · obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem d hm
      have hi : IsIntegral ℤ (a : K) := by
        simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (a : ℤ)))
      rw [ha, Nat.cast_mul, mul_comm (d m : K), mul_assoc]
      exact hi.mul (hd m hm).2.2
    · have hz : f.coeff m = 0 := by simpa [mem_support_iff] using hm
      rw [hz, mul_zero]
      exact isIntegral_zero

theorem coeffMulBound (f g : MvPolynomial ι ℂ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ m ∈ f.support, ‖f.coeff m‖ ≤ A)
    (hg : ∀ m, ‖g.coeff m‖ ≤ B) (m : ι →₀ ℕ) :
    ‖(f * g).coeff m‖ ≤ (f.support.card : ℝ) * (A * B) := by
  classical
  conv_lhs => rw [f.as_sum, Finset.sum_mul, coeff_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro n hn
  rw [coeff_monomial_mul']
  split
  · rw [norm_mul]
    exact mul_le_mul (hf n hn) (hg _) (norm_nonneg _) hA
  · rw [norm_zero]
    exact mul_nonneg hA hB

omit [CharZero K] in
theorem conjugateProductBound (f : MvPolynomial ι K) (σ : J → K →+* ℂ)
    (s : Finset J) (D : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hD : (D : ℝ) ≤ B ^ f.support.card)
    (hf : ∀ j m, m ∈ f.support → ‖σ j (f.coeff m)‖ ≤ B)
    (m : ι →₀ ℕ) :
    ‖(∏ j ∈ s, MvPolynomial.map (σ j) (C (D : K) * f)).coeff m‖ ≤
      ((f.support.card : ℝ) * B ^ (f.support.card + 1)) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split <;> simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
    let g := MvPolynomial.map (σ j) (C (D : K) * f)
    have hsub : g.support ⊆ f.support := by
      intro n hn
      rw [mem_support_iff] at hn ⊢
      intro hz
      exact hn (by unfold g; rw [coeff_map, coeff_C_mul, hz, mul_zero, map_zero])
    have hg : ∀ n ∈ g.support, ‖g.coeff n‖ ≤ B ^ (f.support.card + 1) := by
      intro n hn
      unfold g
      rw [coeff_map, coeff_C_mul, map_mul, map_natCast, norm_mul, Complex.norm_natCast,
        pow_succ]
      exact mul_le_mul hD (hf j n (hsub hn)) (norm_nonneg _) (pow_nonneg hB _)
    refine (coeffMulBound g _ _ _ (by positivity) (by positivity) hg ih m).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)) (by positivity)

/-- The classical multiplicative height inequality written with a positive
leading coefficient and the set of distinct complex conjugates. One may take
the primitive minimal polynomial and its complex roots. -/
def WeilHeightLE (x : K) (H : ℝ) (d : ℕ) : Prop :=
  ∃ (p : Polynomial ℤ) (a : ℕ) (t : Finset ℂ),
    Irreducible p ∧ p.natDegree ≤ d ∧ 0 < a ∧ p.leadingCoeff = (a : ℤ) ∧
    Polynomial.aeval x p = 0 ∧ (∀ σ : K →+* ℂ, σ x ∈ t) ∧
    (a : ℝ) * ∏ z ∈ t, max ‖z‖ 1 ≤ H ^ p.natDegree

theorem weilHeightBounds {x : K} {H : ℝ} {d : ℕ} (hH : 1 ≤ H)
    (hx : WeilHeightLE x H d) :
    (∃ a : ℕ, a ≠ 0 ∧ (a : ℝ) ≤ H ^ d ∧ IsIntegral ℤ ((a : K) * x)) ∧
    ∀ σ : K →+* ℂ, ‖σ x‖ ≤ H ^ d := by
  obtain ⟨p, a, t, _, hd, ha, hl, hp, ht, h⟩ := hx
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a from ha)
  have ht1 : 1 ≤ ∏ z ∈ t, max ‖z‖ 1 := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  have h2 := h.trans (pow_le_pow_right₀ hH hd)
  constructor
  · refine ⟨a, ha.ne', (le_mul_of_one_le_right (by positivity) ht1).trans h2, ?_⟩
    simpa [hl, Algebra.smul_def] using isIntegral_leadingCoeff_smul p x hp
  · intro σ
    exact (Finset.le_prod_max_one (ht σ) (fun z => ‖z‖)).trans
      ((le_mul_of_one_le_left (zero_le_one.trans ht1) h1).trans h2)

end Q484.Quant
