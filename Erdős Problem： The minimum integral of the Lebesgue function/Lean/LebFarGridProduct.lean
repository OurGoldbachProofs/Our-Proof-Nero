import LebBase
open Real MeasureTheory Filter
open scoped Real BigOperators
namespace Leb
theorem grid_product {n : ℕ} (hn : 10 ≤ n) (θ : ℝ)
    {α β : Type} [Fintype α] [Fintype β]
    (k : α → ℤ) (c : α → ℂ) (l : β → ℤ) (d : β → ℂ)
    (hk : ∀ i, |k i| < (n : ℤ)) (hl : ∀ j, |l j| ≤ (n : ℤ))
    (hp : ∀ s : ℝ, ‖(∑ i, c i * Complex.exp ((k i:ℂ)*s*Complex.I)) -
      (poisson (r n) (θ-s):ℂ)‖ ≤ 1/(n:ℝ))
    (hw : ∀ s : ℝ, ‖(∑ j, d j * Complex.exp ((l j:ℂ)*s*Complex.I)) -
      (w s:ℂ)‖ ≤ 4/(n:ℝ)) :
    ∃ f : ℝ → ℂ, (∀ s : ℝ, f s = ∑ i : α × β, (c i.1 * d i.2) *
      Complex.exp (((k i.1 + l i.2 : ℤ):ℂ)*s*Complex.I)) ∧
      (∀ i : α × β, |k i.1 + l i.2| < 2 * (n:ℤ)) ∧
      ∀ s, |(f s).re - poisson (r n) (θ-s) * w s| ≤
        2/(n:ℝ) + |poisson (r n) (θ-s)| * (4/n) := by
  refine ⟨fun s => (∑ i, c i * Complex.exp ((k i:ℂ)*s*Complex.I)) *
    (∑ j, d j * Complex.exp ((l j:ℂ)*s*Complex.I)), ?_, ?_, ?_⟩
  · intro s
    dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Int.cast_add, add_mul, Complex.exp_add]
    ring
  · intro i
    have a := abs_add_le (k i.1) (l i.2)
    have b := hk i.1
    have e := hl i.2
    omega
  · intro s
    have h : (10 : ℝ) ≤ n := by exact_mod_cast hn
    have v : ‖(w s : ℂ)‖ ≤ 1 := by
      simp only [Complex.norm_real, Real.norm_eq_abs, w, abs_abs]
      exact Real.abs_sin_le_one s
    have bound (P W : ℂ) (u : ℝ)
        (a : ‖P - (u:ℂ)‖ ≤ 1/(n:ℝ))
        (b : ‖W - (w s:ℂ)‖ ≤ 4/(n:ℝ)) :
        |(P*W).re - u*w s| ≤ 2/(n:ℝ) + |u| *(4/n) := by
      have t : ‖W‖ ≤ 2 := by
        have d' : 4/(n:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr (by linarith)
        linarith [norm_le_norm_sub_add W (w s:ℂ)]
      have e := Complex.abs_re_le_norm (P*W - ((u*w s:ℝ):ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at e
      refine e.trans ?_
      rw [Complex.ofReal_mul, show P*W - (u:ℂ)*w s =
        (P-u)*W + (u:ℂ)*(W-w s) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      have m := mul_le_mul a t (norm_nonneg _) (by positivity)
      have q := mul_le_mul_of_nonneg_left b (norm_nonneg (u:ℂ))
      rw [Complex.norm_real,Real.norm_eq_abs] at q ⊢
      rw [show 2/(n:ℝ) = (1/n)*2 by ring]
      exact add_le_add m q
    exact bound _ _ _ (hp s) (hw s)
#print axioms grid_product
end Leb
