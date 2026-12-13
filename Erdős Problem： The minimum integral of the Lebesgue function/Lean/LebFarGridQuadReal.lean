import LebFarGridQuad
open Real MeasureTheory
noncomputable section
namespace Leb
theorem grid_quad_real {n : ℕ} (hn : 0 < n) {α : Type*} [Fintype α] (k : α → ℤ) (c : α → ℂ)
    (hk : ∀ i, |k i| < 2*(n:ℤ)) (f : ℝ → ℂ)
    (hf : ∀ s : ℝ, f s = ∑ i, c i * Complex.exp ((k i:ℂ) * s * Complex.I)) :
    Continuous (fun s => (f s).re) ∧
    (∑ j : Fin n × Bool, (f (phi (zeros n) j)).re) / n = (1/π) * (∫ s in (-π)..π, (f s).re) ∧
    (∫ s in (-π)..π, (f s).re * |Real.cos (n*s)|) = (2/π) * (∫ s in (-π)..π, (f s).re) := by
  have cf : Continuous f := by rw [funext hf]; fun_prop
  have re (g : ℝ → ℂ) (h : Continuous g) :
      (∫ s in (-π)..π, g s).re = ∫ s in (-π)..π, (g s).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (h.intervalIntegrable _ _)).symm
  obtain ⟨a,b⟩ := grid_quad hn k c hk f hf
  have a' := congrArg Complex.re a
  have b' := congrArg Complex.re b
  rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp, div_eq_mul_inv, ← Complex.ofReal_inv,
    show (1:ℂ)/π = ((1/π:ℝ):ℂ) by push_cast; rfl] at a'
  rw [show (2:ℂ)/π = ((2/π:ℝ):ℂ) by push_cast; rfl] at b'
  refine ⟨Complex.continuous_re.comp cf,?_,?_⟩
  · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
      sub_zero,Complex.re_sum,re f cf,div_eq_mul_inv] using a'
  · rw [re _ (by fun_prop)] at b'
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
      sub_zero,re f cf] using b'
#print axioms grid_quad_real
end Leb
