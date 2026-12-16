import Mathlib

namespace Q484.Upper

theorem latticeFrequencyCost {G : Type} {n₀ : ℕ} (A₀ : Matrix G (Fin n₀) ℤ)
    (u : Fin n₀ → ℂ) (target : G → ℂ) {m C M : ℕ} {ε δ : ℝ}
    (hm : 4 ≤ m) (hC : (C : ℝ) ≤ 2^(m^2)) (hM : (M : ℝ) ≤ 2^(m^2))
    (hn : n₀ ≤ m) (hA : ∀ g i, ‖(A₀ g i : ℂ)‖ ≤ 2^(m^2))
    (he : 3*ε = (2 : ℝ)^(-(m : ℝ)^4))
    (hd : (2 : ℝ)^(-(m : ℝ)^4/2) ≤ δ)
    (hu : ∀ g, ‖target g - ∑ i, (A₀ g i : ℂ)*u i‖ ≤ δ/2) :
    ∀ g, ‖target g - ∑ i, (A₀ g i : ℂ)*u i‖ +
      (C : ℝ)^2 * (3*ε) * (2*(M : ℝ)+1)^Fintype.card (Fin n₀) *
        ∑ i, ‖(A₀ g i : ℂ)‖ ≤ δ := by
  intro g
  have hbase : 2*(M : ℝ)+1 ≤ (2 : ℝ)^(m^2+2) := by
    rw [pow_add]
    linarith [show (1 : ℝ) ≤ 2^(m^2) from one_le_pow₀ (by norm_num)]
  have hpow : (2*(M : ℝ)+1)^Fintype.card (Fin n₀) ≤ (2 : ℝ)^((m^2+2)*m) := by
    rw [Fintype.card_fin, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hbase _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hn)
  have hsum : ∑ i, ‖(A₀ g i : ℂ)‖ ≤ (2 : ℝ)^(m+m^2) := by
    have hn' : (n₀ : ℝ) ≤ 2^m := by exact_mod_cast hn.trans (Nat.lt_two_pow_self.le)
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hA g i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_add]
    exact mul_le_mul_of_nonneg_right hn' (by positivity)
  have hex : (m : ℝ)^2*2 + ((m : ℝ)^2+2)*m + (m+(m : ℝ)^2) + 1 ≤ (m : ℝ)^4/2 := by
    have hx : 0 ≤ (m : ℝ)-4 := sub_nonneg.mpr (by exact_mod_cast hm)
    linarith [show 0 ≤ ((m : ℝ)-4)^4 + 14*((m : ℝ)-4)^3 +
      66*((m : ℝ)-4)^2 + 106*((m : ℝ)-4) + 6 by positivity]
  have hprod : (C : ℝ)^2 * (2*(M : ℝ)+1)^Fintype.card (Fin n₀) *
      (∑ i, ‖(A₀ g i : ℂ)‖) * 2 ≤ (2 : ℝ)^((m : ℝ)^4/2) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hC 2) hpow (by positivity)
        (by positivity)) hsum (by positivity) (by positivity)) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_succ, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hex)
  have htotal := mul_le_mul_of_nonneg_right hprod
    (by positivity : 0 ≤ (2 : ℝ)^(-(m : ℝ)^4))
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show (m : ℝ)^4/2 + -(m : ℝ)^4 = -(m : ℝ)^4/2 by ring] at htotal
  rw [he]
  linarith [htotal.trans hd, hu g]

end Q484.Upper
