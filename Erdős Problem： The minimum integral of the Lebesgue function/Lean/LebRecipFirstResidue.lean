import LebRecipFirstSquare
open Real MeasureTheory
namespace Leb
noncomputable section
private theorem full_harm (k : ℤ) :
    (∫ s in -π..π, Complex.exp (Complex.I * (k:ℂ) * s)) =
      if k = 0 then (2:ℂ) * π else 0 := by
  split
  · next h => subst k; simp; ring
  · next h =>
    have hn : Complex.I * (k:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex hn]
    have he : Complex.exp (Complex.I * k * (π:ℂ)) =
        Complex.exp (Complex.I * k * ((-π:ℝ):ℂ)) := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨k,?_⟩
      push_cast
      ring
    rw [he,sub_self,zero_div]

theorem wave_residue {N : ℕ} (hN : 0<N) (α : ℝ) (k : ℤ) (hk : |k| < 3*(N:ℤ)) :
    (∫ s in -π..π, ((wave N α s - 4/π*Real.cos (N*s+α):ℝ):ℂ) * Complex.exp (Complex.I*k*s))=0 := by
  have eq (s : ℝ) :
      ((wave N α s - 4/π*Real.cos (N*s+α):ℝ):ℂ) * Complex.exp (Complex.I*k*s) =
      (wave N α s:ℂ)*Complex.exp (Complex.I*k*s) -
      ((2:ℂ)/π*Complex.exp (Complex.I*α)*Complex.exp (Complex.I*((k+N:ℤ):ℂ)*s)
       + (2:ℂ)/π*Complex.exp (-Complex.I*α)*Complex.exp (Complex.I*((k-N:ℤ):ℂ)*s)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul,Complex.ofReal_cos,Complex.cos]
    push_cast
    rw [sub_mul]
    have e (x y z : ℂ) : 4/(π:ℂ)*((x+y)/2)*z =
         2/(π:ℂ)*(x*z)+2/(π:ℂ)*(y*z) := by ring
    rw [e,mul_assoc ((2:ℂ)/π),mul_assoc ((2:ℂ)/π) (Complex.exp (-Complex.I*α))]
    simp only [← Complex.exp_add]
    ring_nf
  simp_rw [eq]
  have hw : IntervalIntegrable (fun s : ℝ => (wave N α s:ℂ)*Complex.exp (Complex.I*k*s)) volume (-π) π := by
    simpa [Complex.real_smul] using (wave_integrable N α (-π) π).smul_continuousOn
      (g := fun s : ℝ => Complex.exp (Complex.I*k*s)) (by fun_prop)
  rw [intervalIntegral.integral_sub hw (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,full_harm,full_harm]
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases a : k = N
  · subst k
    rw [if_neg (by omega),if_pos (by omega),Int.cast_natCast,wave_pos hN]
    field_simp
    <;> ring
  by_cases b : k = -(N:ℤ)
  · subst k
    rw [if_pos (by omega),if_neg (by omega),Int.cast_neg,Int.cast_natCast,wave_neg hN]
    field_simp
    <;> ring
  rw [if_neg (by omega),if_neg (by omega),wave_zero hN α k hk a b]
  ring
#print axioms wave_residue
end
end Leb
