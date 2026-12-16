import Q484.Stopping.Equation

namespace Q484.Stopping

variable {κ : Type*} [Fintype κ]

theorem integralForm_sub (x y : κ → ℤ) (h : κ → ℂ) :
    integralForm ℂ (x - y) h = integralForm ℂ x h - integralForm ℂ y h := by
  simp only [integralForm_apply, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem lattice_eval [DecidableEq κ] (d f : κ → ℤ) (e : κ) (h : κ → ℂ)
    {q L N j : ℤ} (hq : q ≠ 0) (hL : L ≠ 0) (he : h e ≠ 0)
    (hd : ∀ i, q * L * d i = N * ((if i = e then j else 0) + q * f i)) :
    integralForm ℂ d h = ((N : ℂ) * h e / L) *
      ((j : ℂ) / q + integralForm ℂ f h / h e) := by
  have heq : (q : ℂ) * L * integralForm ℂ d h =
      (N : ℂ) * ((j : ℂ) * h e + q * integralForm ℂ f h) := by
    rw [integralForm_apply, integralForm_apply, Finset.mul_sum]
    calc
      _ = ∑ i, (N : ℂ) * ((if i = e then (j : ℂ) * h i else 0) +
          (q : ℂ) * ((f i : ℂ) * h i)) := by
        apply Finset.sum_congr rfl
        intro i _
        have hi := congrArg (fun z : ℤ => (z : ℂ)) (hd i)
        simp only [Int.cast_mul, Int.cast_add, apply_ite, Int.cast_zero] at hi
        rw [← mul_assoc, hi, mul_assoc, add_mul, ite_mul, zero_mul, mul_assoc]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  apply mul_left_cancel₀ (mul_ne_zero hq' hL')
  rw [heq]
  field_simp
  <;> ring

end Q484.Stopping
