import Q484.Local.CoefficientHeight

namespace Q484.AddChange
open Q484.Local NumberField

private theorem product_exp_bound {x y f g : ℝ} {k N : ℕ}
    (hy : 0 ≤ y) (hg : 0 ≤ g) (hx : x ≤ Real.exp f)
    (hyg : y ≤ Real.exp g) (hk : k ≤ N) :
    x * y ^ k ≤ Real.exp (f + N * g) := by
  rw [Real.exp_add]
  refine mul_le_mul hx ?_ (pow_nonneg hy k) (Real.exp_pos _).le
  refine (pow_le_pow_left₀ hy hyg k).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hg)

variable {L : Type*} [Field L] [NumberField L]

private theorem cost_nat_mul (s : Finset (FinitePlace L))
    (g : FinitePlace L → ℝ) (b : InfinitePlace L → ℝ) (N : ℕ) :
    coefficientCost s (fun v => N * g v) (fun v => N * b v) =
      N * coefficientCost s g b := by
  induction N with
  | zero => simp [coefficientCost]
  | succ N ih =>
    simp only [Nat.cast_succ, add_mul, one_mul, coefficientCost_add, ih]

theorem jointEnvelope_multiply {F G : L → Prop} {H A : ℝ}
    (hF : jointEnvelope F H) (hG : jointEnvelope G A) (N : ℕ) :
    jointEnvelope (fun z => z = 0 ∨ ∃ (x y : L) (k : ℕ), F x ∧ G y ∧ k ≤ N ∧ x * y ^ k = z)
      (H + N * A) := by
  obtain ⟨f, a, hf, ha, hfin, hinf, hc⟩ := hF
  obtain ⟨g, b, hg, hb, hfin', hinf', hc'⟩ := hG
  refine ⟨fun v => f v + N * g v, fun v => a v + N * b v,
    fun v => add_nonneg (hf v) (mul_nonneg (Nat.cast_nonneg _) (hg v)),
    fun v => add_nonneg (ha v) (mul_nonneg (Nat.cast_nonneg _) (hb v)), ?_, ?_, ?_⟩
  · rintro v z (rfl | ⟨x, y, k, hx, hy, hk, rfl⟩)
    · rw [map_zero]
      exact (Real.exp_pos _).le
    rw [map_mul, map_pow]
    exact product_exp_bound (NonnegHomClass.apply_nonneg v y) (hg v)
      (hfin v x hx) (hfin' v y hy) hk
  · rintro v z (rfl | ⟨x, y, k, hx, hy, hk, rfl⟩)
    · rw [map_zero, norm_zero]
      exact (Real.exp_pos _).le
    rw [map_mul, map_pow, norm_mul, norm_pow]
    exact product_exp_bound (norm_nonneg _) (hb v) (hinf v x hx) (hinf' v y hy) hk
  intro s
  rw [coefficientCost_add, cost_nat_mul]
  exact add_le_add (hc s) (mul_le_mul_of_nonneg_left (hc' s) (Nat.cast_nonneg _))

end Q484.AddChange
