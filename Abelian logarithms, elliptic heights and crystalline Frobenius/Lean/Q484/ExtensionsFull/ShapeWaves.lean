import Q484.Scales.Paper

namespace Q484.ExtensionsFull
open Filter Q484.Scales
set_option maxHeartbeats 900000

theorem shapeWaves {m D : ℕ → ℕ} (h : PaperScale m D) {a : ℝ} (ha : 0 < a)
    (k : ℕ) (E : ℝ) (hE : 0 ≤ E) :
    ∀ᶠ i in atTop,
    let P := precision a (m i) (D i)
    let R := smoothR (m i)
    let Q := (2:ℝ)^(P*R^(E+1))
    ∀ A waves r size N H : ℕ, A ≤ auxU k (m i) → 1 ≤ A → 0 < r → 0 < H →
      r*(A*(waves+1))^1000 ≤ N → size = N*H → size ≤ 2^(A/2) →
      (waves:ℝ) ≤ Q ∧ (size:ℝ) ≤ Q ∧ (size:ℝ) ≤ (2:ℝ)^(P*R^E) := by
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    (h.U_R k 1 zero_lt_one).def zero_lt_one,
    (h.R_D 1 (by positivity : 0 < 2*a)).def zero_lt_one] with i hm hr hu hd
  intro P R Q A waves r size N H haux hA hrank hH hcap hsize hdim
  have hR : 1 ≤ R := hr
  have hAR : (A:ℝ) ≤ R := by
    simp only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast, abs_of_pos (smoothR_pos _),
      one_mul] at hu
    exact (Nat.cast_le.mpr haux).trans hu
  have hAP : (A:ℝ) ≤ P := by
    have hn : 0 ≤ (D i:ℝ)^(2*a) := by positivity
    simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_pos (smoothR_pos _),
      abs_of_nonneg hn, one_mul] at hd
    exact (hAR.trans hd).trans (le_mul_of_one_le_left hn (by exact_mod_cast hm))
  have hws : waves ≤ size := by
    calc
      waves ≤ waves+1 := Nat.le_succ _
      _ ≤ A*(waves+1) := Nat.le_mul_of_pos_left _ hA
      _ ≤ (A*(waves+1))^1000 := Nat.le_self_pow (by decide) _
      _ ≤ r*(A*(waves+1))^1000 := Nat.le_mul_of_pos_left _ hrank
      _ ≤ N := hcap
      _ ≤ N*H := Nat.le_mul_of_pos_right _ hH
      _ = size := hsize.symm
  have hP := (Nat.cast_nonneg A : (0:ℝ) ≤ A).trans hAP
  have bound (c : ℝ) (hc : 0 ≤ c) : (size:ℝ) ≤ (2:ℝ)^(P*R^c) := by
    have hb : (size:ℝ) ≤ (2:ℝ)^(A:ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hdim.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self A 2))
    exact hb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (hAP.trans (le_mul_of_one_le_right hP (Real.one_le_rpow hR hc))))
  have hq : (size:ℝ) ≤ Q := bound (E+1) (by positivity)
  exact ⟨(Nat.cast_le.mpr hws).trans hq, hq, bound E hE⟩

#print axioms shapeWaves
end Q484.ExtensionsFull
