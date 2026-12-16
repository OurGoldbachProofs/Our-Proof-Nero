import Q484.Quant.Uniform
import Q484.Quant.Support

namespace Q484.Quant

open Filter MvPolynomial

/-- Failure of the polynomial measure produces counterexamples at all scales. -/
theorem polynomial_countersequence {ι : Type*} [Fintype ι]
    (r : ℕ) (E : ℝ) (H cost : MvPolynomial ι ℤ → ℝ)
    (hh : ∀ f m, |(f.coeff m : ℝ)| ≤ H f)
    (h : ¬ ∃ C : ℝ, 0 < C ∧ ∀ f : MvPolynomial ι ℤ,
      f ≠ 0 → f.totalDegree ≤ r → 2 ≤ H f →
      cost f ≤ (2 : ℝ) ^ (C * Real.log (H f) ^ E)) :
    ∃ f : ℕ → MvPolynomial ι ℤ, Tendsto (fun n => H (f n)) atTop atTop ∧
      ∀ n, f n ≠ 0 ∧ (f n).totalDegree ≤ r ∧ 2 ≤ H (f n) ∧
        (2 : ℝ) ^ (Real.log (H (f n)) ^ E) < cost (f n) := by
  let S := {f : MvPolynomial ι ℤ | f ≠ 0 ∧ f.totalDegree ≤ r ∧ 2 ≤ H f}
  have hfin : ∀ B : ℝ, {f | f ∈ S ∧ H f < B}.Finite := by
    intro B
    apply (finiteBoundedPolynomials ι r B).subset
    intro f hf
    exact ⟨hf.1.2.1, fun m => (hh f m).trans hf.2.le⟩
  have hex : ∀ n : ℕ, ∃ f ∈ S, (n : ℝ) ≤ H f ∧
      (2 : ℝ) ^ (Real.log (H f) ^ E) < cost f := by
    intro n
    by_contra! hn
    apply h
    obtain ⟨C,hC,hbound⟩ := uniform_measure S H cost E (fun _ hi => hi.2.2) hfin
      (by
        filter_upwards [eventually_ge_atTop (n : ℝ)] with B hB
        intro f hf hF
        exact hn f hf (hB.trans hF))
    exact ⟨C,hC,fun f hf hd hh' => hbound f ⟨hf,hd,hh'⟩⟩
  choose f hf using hex
  exact ⟨f, tendsto_atTop_mono (fun n => (hf n).2.1) tendsto_natCast_atTop_atTop,
    fun n => ⟨(hf n).1.1, (hf n).1.2.1, (hf n).1.2.2, (hf n).2.2⟩⟩

end Q484.Quant
