import Q484.Upper.TargetJetSize
import Q484.Smooth.GlobalBoxesCard
import Q484.Readout.GridComplete
import Q484.Scales.Absorption

namespace Q484.ChartPhysical
open Filter Q484.Scales Q484.Smooth Q484.Readout Q484.Main Q484.Upper
open scoped Classical
set_option maxHeartbeats 2500000

private theorem signedPow (m a : ℕ) :
    (m:ℝ)^a ≤ (2:ℝ)^((m:ℝ)*(a:ℝ)) := by
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le) _

private theorem signedGrowth {R P : ℝ} (hr : 2 ≤ R) (hp : 1 ≤ P)
    (x : ℝ) (hx : 0 ≤ x) (a : ℝ) (ha : a + 2 ≤ R) (ha' : 0 ≤ a) :
    P * a + 1 + P * R ^ x ≤ P * R ^ (x + 1) := by
  have hR : 1 ≤ R := by linarith
  have h₁ : P ≤ P * R ^ x := le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hR hx)
  have h₂ := mul_le_mul_of_nonneg_right h₁ ha'
  have h₃ := mul_le_mul_of_nonneg_left ha (show 0 ≤ P * R ^ x by linarith)
  rw [Real.rpow_add (by linarith : 0 < R), Real.rpow_one, ← mul_assoc]
  linarith

theorem signedBudget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (n k d₀ : ℕ) {α T : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T) :
    ∀ᶠ j in atTop,
      let m := seq j
      let N := m^k
      let R := smoothR m
      let l := Fintype.card (Fin 1 × Letter (Fin n))
      let J := m * ⌈R⌉₊^(k+65)
      let P := precision α m (deg j)
      let H := ⌈P * R ^ ((d₀+6:ℕ):ℝ)⌉₊
      let s := ((d₀+6:ℕ):ℝ) + 1
      let bits := ⌈P * R ^ (s + T + (k:ℝ) + 70)⌉₊
      ∀ [NeZero N],
      (Fintype.card (JetIndex l J × Multiplicative (FullGrid (Fin n) N)) : ℝ) *
        (1/2:ℝ)^bits ≤ (2:ℝ)^(-P*R^T) ∧
      (2*(m:ℝ)^2 + 1)^l * 2^H ≤ (2:ℝ)^(P*R^((d₀+8:ℕ):ℝ)) := by
  let d := Fintype.card (Fin 1 × Letter (Fin n))
  let a := 2*d + k*Fintype.card (Letter (Fin n))
  filter_upwards [scale.m_top.eventually (targetJetSize19 k d),
    scale.m_top.eventually (eventually_ge_atTop 3), scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop ((a:ℝ) + (3*d:ℕ) + 2))]
    with j hj hm hd hr
  intro m N R l J P H s bits nz
  have hm₃ : 3 ≤ (m:ℝ) := by exact_mod_cast (show 3 ≤ m from hm)
  have hd₁ : 1 ≤ (deg j:ℝ) := by exact_mod_cast hd
  have hmp : (m:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow hd₁ (by positivity : 0 ≤ 2*α))
  have hp : 1 ≤ P := by linarith
  have hr₀ : (a:ℝ) + ((3*l:ℕ):ℝ) + 2 ≤ R := hr
  have hr₂ : 2 ≤ R := by linarith [Nat.cast_nonneg (α:=ℝ) a, Nat.cast_nonneg (α:=ℝ) (3*l)]
  have hr₁ : 1 ≤ R := by linarith
  constructor
  · have hcard : Fintype.card (JetIndex l J × Multiplicative (FullGrid (Fin n) N)) ≤ m^a := by
      rw [Fintype.card_prod, Fintype.card_congr (Multiplicative.toAdd :
        Multiplicative (FullGrid (Fin n) N) ≃ _), Fintype.card_congr (fullGridEquiv (Fin n) N),
        Fintype.card_fun, Fintype.card_fin]
      change _ ≤ m^(2*l + k*Fintype.card (Letter (Fin n)))
      rw [pow_add, pow_mul, pow_mul m k]
      exact Nat.mul_le_mul_right _ ((jetIndex_card_le_pow l J).trans (Nat.pow_le_pow_left hj.1 l))
    have hcost := signedGrowth hr₂ hp T hT (a:ℝ)
      (by linarith [Nat.cast_nonneg (α:=ℝ) (3*l)]) (Nat.cast_nonneg _)
    have hb : P*R^(T+1) ≤ (bits:ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁
        (show T+1 ≤ s+T+(k:ℝ)+70 by
          unfold s
          linarith [Nat.cast_nonneg (α:=ℝ) (d₀+6), Nat.cast_nonneg (α:=ℝ) k]))
        (by linarith : 0 ≤ P)).trans (Nat.le_ceil _)
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans
      ((Nat.cast_pow m a).le.trans (signedPow m a))) (by positivity : 0 ≤ (1/2:ℝ)^bits)).trans ?_
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hcost,hb,mul_le_mul_of_nonneg_right hmp (Nat.cast_nonneg (α:=ℝ) a)]
  · have hbase : 2*(m:ℝ)^2 + 1 ≤ (m:ℝ)^3 := by
      nlinarith [sq_nonneg ((m:ℝ)-1), mul_le_mul_of_nonneg_right hm₃ (sq_nonneg (m:ℝ))]
    have hcost := signedGrowth hr₂ hp ((d₀+6:ℕ):ℝ) (Nat.cast_nonneg _) ((3*l:ℕ):ℝ)
      (by linarith [Nat.cast_nonneg (α:=ℝ) a]) (Nat.cast_nonneg _)
    have hH : (H:ℝ) ≤ P * R ^ ((d₀+6:ℕ):ℝ) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (by linarith : 0 ≤ P)
        (Real.rpow_nonneg (by linarith : 0 ≤ R) _))).le
    have hpow := pow_le_pow_left₀ (by positivity) hbase l
    rw [← pow_mul] at hpow
    refine (mul_le_mul_of_nonneg_right (hpow.trans (signedPow m (3*l)))
      (by positivity : 0 ≤ (2:ℝ)^H)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁
      (show ((d₀+6:ℕ):ℝ)+1 ≤ ((d₀+8:ℕ):ℝ) by push_cast; linarith)) (by linarith : 0 ≤ P))
    linarith only [hcost,hH,mul_le_mul_of_nonneg_right hmp (Nat.cast_nonneg (α:=ℝ) (3*l))]

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.signedBudget

