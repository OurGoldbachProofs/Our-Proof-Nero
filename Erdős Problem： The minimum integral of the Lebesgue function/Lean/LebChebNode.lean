import LebChebNodeDer
open Real MeasureTheory Filter
noncomputable section
namespace Leb
variable {n : ℕ}

theorem cheb_basis_eq (j : Fin n) (t : ℝ) (hne : Real.cos t ≠ zeros n j) :
    |basis (zeros n) j (Real.cos t)| = Real.sin (angle n j) / n *
      (|Real.cos (n*t)| / |Real.cos t - zeros n j|) := by
  have hn : (0:ℝ) < n := by exact_mod_cast Fin.pos j
  have h := cheb_omit_abs j
  have hden : |chebOmit j (angle n j)| ≠ 0 := by
    intro e
    rw [e,mul_zero] at h
    linarith
  have eq : basis (zeros n) j (Real.cos t) = chebOmit j t / chebOmit j (angle n j) := by
    unfold basis chebOmit
    rw [Finset.prod_div_distrib, mul_div_mul_left _ _ (by positivity)]
    rfl
  rw [eq, abs_div, ← cheb_factor j, abs_mul]
  have hp := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  field_simp
  nlinarith [congrArg (fun u => u * |chebOmit j t|) h]

theorem cheb_node (hn : 1 ≤ n) :
    integral (zeros n) = ∑ j : Fin n, Real.sin (angle n j) / n *
      ∫ t in (0:ℝ)..π, |Real.cos (n*t)| * (Real.sin t/|Real.cos t-Real.cos (angle n j)|) := by
  have cont (j : Fin n) : Continuous (fun y => |basis (zeros n) j y|) := by
    unfold basis
    fun_prop
  unfold integral lebesgue
  rw [intervalIntegral.integral_finsetSum (fun j _ => (cont j).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl ?_
  intro j _
  have eq := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π)
    (f := Real.cos) (f' := fun t => -Real.sin t)
    (fun t _ => Real.hasDerivAt_cos t) (by fun_prop) (cont j)
  rw [Real.cos_zero,Real.cos_pi] at eq
  conv_rhs at eq => rw [intervalIntegral.integral_symm]
  rw [← neg_neg (∫ y in (-1:ℝ)..1, |basis (zeros n) j y|), ← eq,
    ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  have hne' : ∀ᵐ t : ℝ, t ≠ angle n j := by
    rw [ae_iff]
    simp
  filter_upwards [hne'] with t ht
  intro ht'
  rw [Set.uIoc_of_le Real.pi_pos.le] at ht'
  have ha := cheb_angle_mem j
  have hne : Real.cos t ≠ zeros n j :=
    fun eq => ht (Real.injOn_cos ⟨ht'.1.le,ht'.2⟩ ⟨ha.1.le,ha.2.le⟩ eq)
  simp only [Function.comp_apply,cheb_basis_eq j t hne,zeros]
  ring
#print axioms cheb_node
end Leb
