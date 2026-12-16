import Q484.TraceFull.FloorScale
import Q484.Scales.Absorption

namespace Q484.TraceNext
open Q484.Scales Q484.TraceFull Filter Asymptotics

theorem installDouble {R t : ℝ} (hR : 2 ≤ R) (ht : 0 ≤ t) :
    (2*R)^t ≤ R^(2*t) := by
  have hr : 0 ≤ R := by linarith
  rw [Real.rpow_mul hr, Real.rpow_two, sq]
  exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hR hr) ht

theorem installGain {R z C z₁ Pwide : ℝ} (hR : 2 ≤ R) (hz : 0 ≤ z)
    (hC : 0 ≤ C) (hz₁ : 0 ≤ z₁) (hp : 0 ≤ Pwide) :
    (2*R)^z ≤ R^(2*z) ∧ (2*R)^C ≤ R^(2*C) ∧ (2*R)^z₁ ≤ R^(2*z₁) ∧
    ∀ y : ℝ, y ≤ (2 : ℝ)^(Pwide*(2*R)^z) → y ≤ (2 : ℝ)^(Pwide*R^(2*z)) := by
  refine ⟨installDouble hR hz, installDouble hR hC, installDouble hR hz₁, ?_⟩
  intro y hy
  exact hy.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (installDouble hR hz) hp))

/-- For fixed arity, every side is eventually at most the square of the
level, and the product costs at most 2*k*m bits. -/
theorem installLengths {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    (k : ℕ) (a : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ i in atTop,
      let m := M i
      let R := smoothR m
      ∀ lengths : Fin k → ℕ,
        (∀ t, (lengths t : ℝ) ≤ (m : ℝ)*(⌊D i⌋₊ : ℝ)^(2*a)*(2*R)^C) →
        ((∏ t, lengths t : ℕ) : ℝ) ≤ (2 : ℝ)^((m : ℝ)*R^(1 : ℝ)) := by
  have h := floor_scale hm hd hr hl
  filter_upwards [h.precision_square a (2*C),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 2),
    (smooth_top.comp hm).eventually (eventually_ge_atTop (2*(k : ℝ)))] with i hs hR hk
  intro m R lengths hside
  have bound (t : Fin k) : lengths t ≤ m^2 := by
    have ht : (lengths t : ℝ) ≤ (m : ℝ)^2 :=
      (hside t).trans ((mul_le_mul_of_nonneg_left (installDouble hR hC)
        (by positivity : 0 ≤ (m : ℝ)*(⌊D i⌋₊ : ℝ)^(2*a))).trans hs)
    exact_mod_cast ht
  have total : (∏ t, lengths t) ≤ 2^(m*(2*k)) := by
    calc
      _ ≤ ∏ _t : Fin k, m^2 := Finset.prod_le_prod (fun t _ => bound t)
      _ = m^(2*k) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
      _ ≤ (2^m)^(2*k) := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
      _ = _ := (pow_mul _ _ _).symm
  refine le_trans (by exact_mod_cast total :
    ((∏ t, lengths t : ℕ) : ℝ) ≤ (2 : ℝ)^(m*(2*k))) ?_
  rw [← Real.rpow_natCast, Real.rpow_one]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  exact mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)

end Q484.TraceNext
