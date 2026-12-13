import Mathlib
open Real MeasureTheory Filter
open scoped ComplexConjugate
namespace Leb
noncomputable section
def wave (N : ℕ) (α s : ℝ) : ℝ := Real.sign (Real.cos (N*s+α))

theorem wave_integrable (N : ℕ) (α a b : ℝ) : IntervalIntegrable (wave N α) volume a b := by
  apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun'
  · apply Measurable.aestronglyMeasurable
    unfold wave Real.sign
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const)
  · apply Eventually.of_forall
    intro x
    change ‖Real.sign _‖ ≤ (1:ℝ)
    rcases Real.sign_apply_eq (Real.cos (N*x+α)) with h|h|h <;> simp [h]

private def phase (s : ℝ) := (Real.sign (Real.cos s) : ℂ) * Complex.exp (s * Complex.I)
private theorem phase_period : Function.Periodic phase π := by
  intro s
  simp [phase,Real.cos_add_pi,Real.sign_neg,add_mul,Complex.exp_add,Complex.exp_pi_mul_I]

private theorem phase_one : (∫ s in -(π/2)..π/2, phase s) = 2 := by
  have h := integral_exp_mul_I_eq_sin (π/2)
  rw [Real.sin_pi_div_two] at h
  refine Eq.trans ?_ (h.trans (by simp))
  apply intervalIntegral.integral_congr_ae
  have nz : ∀ᵐ s : ℝ ∂volume, s ≠ π/2 := by simp [ae_iff]
  filter_upwards [nz] with s hs mem
  rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : -(π/2) ≤ π/2)] at mem
  simp [phase,Real.sign_of_pos (Real.cos_pos_of_mem_Ioo ⟨mem.1,lt_of_le_of_ne mem.2 hs⟩)]

theorem wave_pos {N : ℕ} (hN : 0 < N) (α : ℝ) :
    (∫ s in -π..π, (wave N α s : ℂ) * Complex.exp (Complex.I * (N : ℂ) * s)) =
    4 * Complex.exp (-Complex.I * α) := by
  have i : ∀ a b, IntervalIntegrable phase volume a b := by
    intro a b
    unfold phase
    simpa [wave,Complex.real_smul] using (wave_integrable 1 0 a b).smul_continuousOn
      (g := fun s : ℝ => Complex.exp (s * Complex.I)) (by fun_prop)
  have base (t : ℝ) : (∫ s in t..t+π, phase s) = 2 := by
    rw [phase_period.intervalIntegral_add_eq t (-(π/2)),show -(π/2)+π=π/2 by ring,phase_one]
  have e (s : ℝ) : (wave N α s : ℂ) * Complex.exp (Complex.I * (N : ℂ) * s) =
      phase (N*s+α) * Complex.exp (-Complex.I * α) := by
    unfold wave phase
    rw [mul_assoc _ (Complex.exp _) _,← Complex.exp_add]
    push_cast
    congr 2
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_mul_add phase
    (by positivity : (N : ℝ) ≠ 0),show (N : ℝ)*π+α = N*(-π)+α+(2*(N:ℤ)) • π by
      rw [zsmul_eq_mul]; push_cast; ring,phase_period.intervalIntegral_add_zsmul_eq _ _ i,base,
    zsmul_eq_mul,Complex.real_smul]
  push_cast
  have n0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  <;> ring

theorem wave_neg {N : ℕ} (hN : 0 < N) (α : ℝ) :
    (∫ s in -π..π, (wave N α s : ℂ) * Complex.exp (Complex.I * (-(N : ℂ)) * s)) =
    4 * Complex.exp (Complex.I * α) := by
  have h := congrArg (fun z : ℂ => conj z) (wave_pos hN α)
  simp only [← intervalIntegral.intervalIntegral_conj,map_mul,← Complex.exp_conj,
    Complex.conj_I,Complex.conj_ofReal,map_neg,map_natCast] at h
  simpa [mul_neg,neg_mul,map_ofNat] using h

theorem wave_zero {N : ℕ} (hN : 0 < N) (α : ℝ) (k : ℤ) (hk : |k| < 3 * (N : ℤ))
    (hp : k ≠ N) (hm : k ≠ -(N : ℤ)) :
    (∫ s in -π..π, (wave N α s : ℂ) * Complex.exp (Complex.I * (k : ℂ) * s)) = 0 := by
  let f (s : ℝ) := (wave N α s : ℂ) * Complex.exp (Complex.I * (k : ℂ) * s)
  have per : Function.Periodic f (2*π) := by
    intro s
    unfold f wave
    rw [show (N:ℝ)*(s+2*π)+α=N*s+α+N*(2*π) by ring,Real.cos_add_nat_mul_two_pi]
    push_cast
    rw [show Complex.I * (k:ℂ) * (s+2*(π:ℂ)) =
        Complex.I*k*s+k*(2*(π:ℂ)*Complex.I) by ring,Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I,mul_one]
  let c := Complex.exp (Complex.I * k * ((π / N : ℝ) : ℂ))
  have ne : c ≠ -1 := by
    intro hc
    rw [← Complex.exp_pi_mul_I] at hc
    obtain ⟨m,he⟩ := Complex.exp_eq_exp_iff_exists_int.mp hc
    have im := congrArg Complex.im he
    simp [Complex.mul_im,Complex.mul_re] at im
    have eq : (k:ℝ) = N*(1+2*(m:ℝ)) := by
      have nn : (N:ℝ) ≠ 0 := by positivity
      field_simp at im
      linear_combination im
    have e : k = (N:ℤ)*(1+2*m) := by exact_mod_cast eq
    obtain ⟨l,u⟩ := abs_lt.mp hk
    by_cases h : m ≤ -2
    · nlinarith
    by_cases g : 1 ≤ m
    · nlinarith
    have : m = -1 ∨ m = 0 := by omega
    rcases this with rfl|rfl <;> simp at e <;> contradiction
  have shift (s : ℝ) : f (s+π/N) = (-c)*f s := by
    unfold f wave c
    rw [show (N:ℝ)*(s+π/N)+α=N*s+α+π by
      have : (N:ℝ) ≠ 0 := by positivity
      field_simp
      <;> ring,Real.cos_add_pi,Real.sign_neg,Complex.ofReal_neg,Complex.ofReal_add,
      mul_add,Complex.exp_add]
    ring
  have h : (∫ s in -π..π, f (s+π/N)) = ∫ s in -π..π, f s := by
    rw [intervalIntegral.integral_comp_add_right]
    convert per.intervalIntegral_add_eq (-π+π/N) (-π) using 1 <;> ring_nf
  simp_rw [shift,intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.mp (show (-c-1)*(∫ s in -π..π, f s) = 0 by
    rw [sub_mul,h,one_mul,sub_self])).resolve_left (by intro e; apply ne; linear_combination -e)
#print axioms wave_zero
#print axioms wave_pos
#print axioms wave_neg
end
end Leb
