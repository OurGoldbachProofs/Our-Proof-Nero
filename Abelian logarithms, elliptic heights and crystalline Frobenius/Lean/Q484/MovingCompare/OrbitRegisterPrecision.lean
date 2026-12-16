import Q484.MovingCompare.OrbitReadoutPrecision

namespace Q484.MovingCompare

theorem orbit_register_precision {p R α B : ℝ} {t : ℕ} (hp : 1 ≤ p) (hr : 20 ≤ R)
    (hα : 0 ≤ α) (ht : t ≤ ⌈R⌉₊^2)
    (h : B ≤ 2*(p*R^(α+2+3))+2) :
    let bits := ⌈p*R^(α+2+3+3)⌉₊
    B*(t:ℝ) + 3*((7*p/4+1)/3) ≤ (bits:ℝ) := by
  intro bits
  have hR : 1 ≤ R := by linarith
  have hbase : p ≤ p*R^(α+2+3) := le_mul_of_one_le_right (by linarith)
    (Real.one_le_rpow hR (by positivity))
  have hb : B ≤ 4*(p*R^(α+2+3)) := by linarith
  have hceil : (⌈R⌉₊:ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hR)]
  have ht' : (t:ℝ) ≤ (2*R)^2 :=
    (show (t:ℝ) ≤ (⌈R⌉₊:ℝ)^2 by exact_mod_cast ht).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil 2)
  have hbig : p ≤ p*R^(α+2+3+2) := le_mul_of_one_le_right (by linarith)
    (Real.one_le_rpow hR (by positivity))
  have hcost : B*(t:ℝ) ≤ 16*(p*R^(α+2+3+2)) := by
    refine (mul_le_mul hb ht' (Nat.cast_nonneg _) (by linarith only [hp,hbase])).trans ?_
    rw [Real.rpow_add (by linarith : 0 < R) (α+2+3) 2,Real.rpow_two]
    exact le_of_eq (by ring)
  have hbits : p*R^(α+2+3+2)*R ≤ (bits:ℝ) := by
    rw [mul_assoc,← Real.rpow_add_one (by linarith : R ≠ 0)]
    rw [show α+2+3+2+1 = α+2+3+3 by ring]
    exact Nat.le_ceil _
  linarith only [hcost,hbits,hbig,hp,mul_le_mul_of_nonneg_left hr (zero_le_one.trans (hp.trans hbig))]

end Q484.MovingCompare
