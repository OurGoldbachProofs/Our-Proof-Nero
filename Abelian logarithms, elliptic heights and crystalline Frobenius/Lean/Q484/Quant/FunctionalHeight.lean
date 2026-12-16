import Q484.Quant.Input
import Q484.Stopping.SectionBasisSharp
import Q484.Stopping.SectionRank
import Q484.Stopping.SmallerBudget

namespace Q484.Quant
open Q484.Main Q484.Readout Q484.Stopping

theorem integral_form_coeff_bound {κ : Type} [Fintype κ] (f : κ → ℤ) (i : κ) :
    ((f i).natAbs : ℝ) ≤ ‖(integralForm ℂ f).toContinuousLinearMap‖ := by
  classical
  let e : κ → ℂ := Pi.single i 1
  have he : ‖e‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    by_cases h : j = i
    · simp [e,h]
    · simp [e,Pi.single_eq_of_ne h]
  have hval : integralForm ℂ f e = (f i : ℂ) := by
    rw [integralForm_apply, Finset.sum_eq_single i]
    · simp [e]
    · intro j _ h
      simp [e, Pi.single_eq_of_ne h]
    · simp
  have h := ((integralForm ℂ f).toContinuousLinearMap.le_opNorm e).trans
    (mul_le_of_le_one_right (norm_nonneg _) he)
  change ‖integralForm ℂ f e‖ ≤ _ at h
  rw [hval, Complex.norm_intCast] at h
  simpa using h

namespace QuantitativeInput
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    {r u : ℕ} {E : ℝ} {z : ι → K} (x : QuantitativeInput r u E z)

theorem coeff_bound (n : ℕ) (w : Fin (Fintype.card ι * r) → Letter ι) :
    ((x.c n w).natAbs : ℝ) ≤ x.B * coeffHeight (x.f n) :=
  (integral_form_coeff_bound _ _).trans (x.bound n)

theorem coeff_nat_bound (n : ℕ) (w : Fin (Fintype.card ι * r) → Letter ι) :
    (x.c n w).natAbs ≤ ⌈x.B * coeffHeight (x.f n)⌉₊ := by
  exact_mod_cast (x.coeff_bound n w).trans (Nat.le_ceil _)

theorem section_log_cost (n R : ℕ) (hR : 0 < R) :
    Real.log ((max R ⌈x.B * coeffHeight (x.f n)⌉₊ : ℕ) : ℝ) ≤
      Real.log R + Real.log (x.B + 1) + Real.log (coeffHeight (x.f n)) := by
  have hB := x.hB
  have hh := coeffHeight_min (x.f n)
  have hp : 0 < coeffHeight (x.f n) := by linarith
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hpos : 0 < (R : ℝ) := by linarith
  have hs : 1 ≤ (x.B + 1) * coeffHeight (x.f n) := by nlinarith
  rw [← Real.log_mul hpos.ne' (by positivity), ← Real.log_mul (by positivity) hp.ne',
    Nat.cast_max, mul_assoc]
  apply Real.log_le_log (lt_of_lt_of_le hpos (le_max_left _ _))
  apply max_le (le_mul_of_one_le_right hpos.le hs)
  apply le_trans _ (le_mul_of_one_le_left (by linarith) hr)
  linarith [Nat.ceil_lt_add_one (show 0 ≤ x.B * coeffHeight (x.f n) by positivity)]

theorem section_basis (n : ℕ) (F : Set ((Fin (Fintype.card ι * r) → Letter ι) → ℤ))
    (R : ℕ) (hR : 0 < R) (hF : ∀ f ∈ F, ∀ w, (f w).natAbs ≤ R) :
    let V := equationSpace ℚ F ⊓ LinearMap.ker (integralForm ℚ (x.c n))
    ∃ a m : ℕ, a + m = Fintype.card (Fin (Fintype.card ι * r) → Letter ι) ∧
      ∃ b : Module.Basis (Fin m) ℤ (rationalLattice V),
        (∀ i w, |(b i).val w| ≤ (a.factorial : ℤ) * (R : ℤ)^(a-1) *
          ((max R ⌈x.B * coeffHeight (x.f n)⌉₊ : ℕ) : ℤ) * m) ∧
        V = Submodule.span ℚ (Set.range fun i => fun w => ((b i).val w : ℚ)) := by
  intro V
  have hv : V = equationSpace ℚ (insert (x.c n) F) := by
    ext y
    simp only [V, Submodule.mem_inf, LinearMap.mem_ker, equationSpace_iff,
      Set.forall_mem_insert]
    exact and_comm
  have hi : rationalLattice V = integralSolutions (insert (x.c n) F) := by
    rw [hv, rationalLattice_equations]
  obtain ⟨a,m,ham,b,hb,hs⟩ := sectionBasisSharp F (x.c n) R _ hF
    (x.coeff_nat_bound n) (hR.trans_le (le_max_left _ _))
  rw [hi]
  exact ⟨a,m,ham,b,hb,hv.trans hs⟩

theorem section_side_log (n R a m : ℕ) (hR : 0 < R) (hm : 0 < m) :
    Real.log ((a.factorial : ℝ) * (R : ℝ)^(a-1) *
      ((max R ⌈x.B * coeffHeight (x.f n)⌉₊ : ℕ) : ℝ) * m) ≤
      Real.log (a.factorial : ℝ) + Real.log (m : ℝ) +
        (((a-1 : ℕ) : ℝ) + 1) * Real.log R + Real.log (x.B+1) +
        Real.log (coeffHeight (x.f n)) := by
  have ht : 0 < (max R ⌈x.B * coeffHeight (x.f n)⌉₊ : ℕ) :=
    hR.trans_le (le_max_left _ _)
  have hf := Nat.factorial_pos a
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  linarith [x.section_log_cost n R hR]

end QuantitativeInput
end Q484.Quant

