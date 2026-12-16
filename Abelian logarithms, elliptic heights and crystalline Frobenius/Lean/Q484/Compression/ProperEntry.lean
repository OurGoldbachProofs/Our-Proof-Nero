import Q484.Compression.PhaseTensor
import Q484.Compression.IdentityPhase
import Q484.Compression.ExpSplit

namespace Q484.Compression
open Q484.Smooth MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem properExponent_degree (full : Finset σ) (v : Fin (fullᶜ).card → ℕ) :
    (properExponent full v).degree = jetDegree v := by
  rw [← blockDegree_split full]
  have hz : blockDegree full (properExponent full v) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [properExponent, hi]
  rw [hz, add_zero, blockDegree, ← Finset.sum_attach, jetDegree]
  rw [← (Finset.equivFin fullᶜ).sum_comp v]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val ∉ full := Finset.mem_compl.mp i.property
  simp [properExponent, hi]

omit [Fintype σ] in
private theorem restricted_power_bound (s : Finset σ) (r : σ → ℂ) (R : ℝ)
    (hR : 0 ≤ R) (hr : ∀ i ∈ s, ‖r i‖ ≤ R) (n : ℕ) (d : σ →₀ ℕ) :
    ‖((∑ i ∈ s, C (r i) * X i)^n).coeff d‖ ≤ ((s.card : ℝ) * R)^n := by
  induction n generalizing d with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]
    split <;> simp
  | succ n ih =>
    rw [pow_succ', Finset.sum_mul, coeff_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ s, R * ((s.card : ℝ) * R)^n := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_assoc, coeff_C_mul, norm_mul, coeff_X_mul']
        apply mul_le_mul (hr i hi) _ (norm_nonneg _) hR
        split
        · exact ih _
        · rw [norm_zero]; positivity
      _ = _ := by simp [pow_succ', mul_assoc]

omit [Fintype σ] in
theorem restricted_phase_coeff_bound (s : Finset σ) (K : ℕ) (r : σ → ℂ) (R : ℝ)
    (hR : 0 ≤ R) (hr : ∀ i ∈ s, ‖r i‖ ≤ R) (d : σ →₀ ℕ) :
    ‖(phaseCoupling K expWeight (∑ i ∈ s, C (r i) * X i)).coeff d‖ ≤
      ((s.card : ℝ) * R)^d.degree := by
  let P : MvPolynomial σ ℂ := ∑ i ∈ s, C (r i) * X i
  have hh : P.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (r i) i
  have hz (n : ℕ) (hne : n ≠ d.degree) : (C (expWeight n) * P^n).coeff d = 0 := by
    have h : (P ^ n).IsHomogeneous n := by simpa using hh.pow n
    rw [coeff_C_mul, h.coeff_eq_zero (Ne.symm hne), mul_zero]
  change ‖(phaseCoupling K expWeight P).coeff d‖ ≤ _
  rw [phaseCoupling, coeff_sum]
  by_cases h : d.degree ∈ Finset.range K
  · rw [Finset.sum_eq_single_of_mem d.degree h (fun i _ hi => hz i hi), coeff_C_mul, norm_mul]
    have hw : ‖expWeight d.degree‖ ≤ 1 := by
      rw [expWeight, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos d.degree)
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans
      (restricted_power_bound s r R hR hr d.degree d)
  · rw [Finset.sum_eq_zero (fun i hi => hz i (fun he => h (he ▸ hi))), norm_zero]
    positivity

theorem properTaylor_phase_bound (full : Finset σ) (J K : ℕ) (r : σ → ℂ) (R : ℝ)
    (hR : 0 ≤ R) (hr : ∀ i ∈ fullᶜ, ‖r i‖ ≤ R)
    (a b : JetIndex (fullᶜ).card J) :
    ‖properTaylor full J (phaseCoupling K expWeight
      (∑ i ∈ fullᶜ, C (phaseCoordinates (identitySelections σ) (identityMatrix σ) r i) * X i))
      a b‖ ≤ (max 1 ((fullᶜ).card * R)) ^ J := by
  rw [identity_phase, properTaylor, Matrix.of_apply]
  split
  · refine (restricted_phase_coeff_bound fullᶜ K r R hR hr _).trans ?_
    rw [properExponent_degree]
    refine (pow_le_pow_left₀ (by positivity) (le_max_right (1 : ℝ) _) _).trans ?_
    apply pow_le_pow_right₀ (le_max_left _ _)
    exact (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => Nat.sub_le (a.val i) (b.val i))).trans a.property.le
  · rw [norm_zero]; positivity

end Q484.Compression
