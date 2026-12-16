import Q484.ChartPhysical.PaperBudget
import Q484.ChartPhysical.Order

namespace Q484.ChartPhysical
open Filter Q484.Scales Q484.Smooth Q484.Readout Q484.Main Q484.TraceNext Q484.Upper
open scoped Classical
set_option maxHeartbeats 2500000

private theorem quarterBudget (m a d₀ : ℕ) (R T : ℝ) (M : ℕ) (hm : 1 ≤ (m:ℝ))
    (hr : 4*(a:ℝ)+8 ≤ R) (hd : ⌈T⌉₊ ≤ d₀)
    (hM : (m:ℝ)*R^((d₀+1:ℕ):ℝ) ≤ M) :
    (m:ℝ)*a + (m:ℝ)*R^T ≤ ((M/4:ℕ):ℝ) := by
  have hr₁ : 1 ≤ R := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have ht : T ≤ (d₀:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hd)
  have h₁ : (m:ℝ) ≤ (m:ℝ)*R^(d₀:ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hr₁ (Nat.cast_nonneg _))
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) a)
  have h₃ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ ht)
    (Nat.cast_nonneg (α:=ℝ) m)
  have h₄ := mul_le_mul_of_nonneg_left hr (show 0 ≤ (m:ℝ)*R^(d₀:ℝ) by linarith)
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_add (by linarith : 0 < R), Real.rpow_one,
    ← mul_assoc] at hM
  have hq : (M:ℝ) ≤ 4*((M/4:ℕ):ℝ)+3 := by
    exact_mod_cast (show M ≤ 4*(M/4)+3 by omega)
  linarith

theorem paperOriginalBudget {seq aux : ℕ → ℕ} (scale : PaperScale seq aux)
    (n k d₀ l : ℕ) (paper : Bool) {T : ℝ} (hd : ⌈T⌉₊ ≤ d₀) :
    ∀ᶠ j in atTop,
      let m := seq j
      let N := m^k
      let R := smoothR m

      let J := sectionOrder paper m k
      let M := ⌈precision 0 m (aux j) * R^((d₀+1:ℕ):ℝ)⌉₊
      ∀ [NeZero N], (Fintype.card (JetIndex l J × FullGrid (Fin n) N):ℝ) *
        (1/2:ℝ)^(M/4) ≤ (2:ℝ)^(-(m:ℝ)*R^T) := by
  let d := l
  let a := 2*d + k*Fintype.card (Letter (Fin n))
  filter_upwards [scale.m_top.eventually (targetJetSize19 k d),
    scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (4*(a:ℝ)+8))]
    with j hj hm hr
  intro m N R J M nz
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hr₀ : 4*(a:ℝ)+8 ≤ R := hr
  have hr₁ : 1 ≤ R := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have hJ : J ≤ m^2 := (sectionOrder_le paper m k).trans hj.1
  have hcard : Fintype.card (JetIndex l J × FullGrid (Fin n) N) ≤ m^a := by
    rw [Fintype.card_prod, Fintype.card_congr (fullGridEquiv (Fin n) N),
      Fintype.card_fun, Fintype.card_fin]
    change _ ≤ m^(2*l + k*Fintype.card (Letter (Fin n)))
    rw [pow_add, pow_mul, pow_mul m k]
    exact Nat.mul_le_mul_right _ ((jetIndex_card_le_pow l J).trans (Nat.pow_le_pow_left hJ l))
  have hcost := quarterBudget m a d₀ R T M hm₁ hr₀ hd (by
    unfold M
    simp only [precision,mul_zero,Real.rpow_zero,mul_one]
    exact Nat.le_ceil _)
  have hpow : (m:ℝ)^a ≤ (2:ℝ)^((m:ℝ)*(a:ℝ)) := by
    rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).le) _
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans
    ((Nat.cast_pow m a).le.trans hpow)) (by positivity : 0 ≤ (1/2:ℝ)^(M/4))).trans ?_
  rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [hcost]

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.paperOriginalBudget

