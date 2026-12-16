import Q484.Scales.PaperDefs

namespace Q484.Scales
open Real

noncomputable def upperQ (a : ℝ) (m D : ℕ) : ℕ := ⌈(m : ℝ) * (D : ℝ) ^ (a / 2)⌉₊

theorem threshold_precision {D : ℕ} (hD : 0 < D) (m : ℕ) (a : ℝ) :
    (D : ℝ)^(-a) * 2 * (precision a m D / 3) =
      2 / 3 * ((m : ℝ) * (D : ℝ)^a) := by
  have hp : (0 : ℝ) < D := by exact_mod_cast hD
  unfold precision
  have h : (D : ℝ)^(-a) * (D : ℝ)^(2*a) = (D : ℝ)^a := by
    rw [← Real.rpow_add hp, show -a + 2*a = a by ring]
  rw [← h]
  ring

theorem upperQ_bounds {m D : ℕ} {a : ℝ} (hm : 0 < m) (hD : 0 < D)
    (h : 12 ≤ (D : ℝ) ^ (a/2)) :
    (m : ℝ) * (D : ℝ) ^ (a/2) ≤ (upperQ a m D : ℝ) ∧
    6 * (upperQ a m D : ℝ) ≤ (m : ℝ) * (D : ℝ)^a := by
  have hp : (0 : ℝ) < D := by exact_mod_cast hD
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have h₁ : 1 ≤ (m : ℝ) * (D : ℝ) ^ (a/2) := one_le_mul_of_one_le_of_one_le hm' (by linarith)
  refine ⟨Nat.le_ceil _, ?_⟩
  have h₂ : (upperQ a m D : ℝ) < (m : ℝ) * (D : ℝ) ^ (a/2) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ (m : ℝ) * (D : ℝ) ^ (a/2))
  rw [mul_assoc _ _ ((D : ℝ)^(a/2)), ← Real.rpow_add hp, show a/2 + a/2 = a by ring] at h₃
  linarith

theorem upper_grid_budget {m D t : ℕ} {a fieldCost discCost normG : ℝ}
    (hm : 0 < m) (hD : 0 < D) (h : 12 ≤ (D : ℝ) ^ (a/2))
    (hfield : fieldCost + discCost ≤ (m : ℝ) * (D : ℝ) ^ (a/2))
    (hgrid : (t : ℝ) * (normG / log 2) ≤ (m : ℝ) * (D : ℝ) ^ (a/2)) :
    fieldCost + discCost + upperQ a m D + t * (normG / log 2) + upperQ a m D ≤
      (D : ℝ)^(-a) * 2 * (precision a m D / 3) := by
  rw [threshold_precision hD]
  obtain ⟨hl, hu⟩ := upperQ_bounds hm hD h
  linarith

theorem grid_norm_budget {t n bits : ℕ} {U J W normG : ℝ}
    (hU : 1 ≤ U) (ht : (t : ℝ) ≤ U^100) (hn : (n : ℝ) ≤ U)
    (hb : (bits : ℝ) ≤ W) (hj : J ≤ W * log 2)
    (hnorm : normG = 2 * ((bits : ℝ) * log 2) + (n : ℝ) * (2 * ((bits : ℝ) * log 2) + J)) :
    (t : ℝ) * (normG / log 2) ≤ 5 * U^101 * W := by
  have hW : 0 ≤ W := le_trans (by positivity) hb
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hJ := (div_le_iff₀ h2).mpr hj
  have he : normG / log 2 = 2 * (bits : ℝ) + n * (2 * (bits : ℝ) + J / log 2) := by
    rw [hnorm]
    field_simp

  rw [he]
  have hu : 0 < U := by linarith
  calc
    _ ≤ (t : ℝ) * (5 * U * W) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h₁ := mul_le_mul_of_nonneg_left (show 2 * (bits : ℝ) + J / log 2 ≤ 3 * W by linarith)
        (Nat.cast_nonneg (α := ℝ) n)
      linarith [mul_le_mul_of_nonneg_right hn hW, mul_le_mul_of_nonneg_right hU hW]
    _ ≤ U^100 * (5 * U * W) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by rw [show (101 : ℕ) = 100 + 1 by decide, pow_succ]; ring

end Q484.Scales
