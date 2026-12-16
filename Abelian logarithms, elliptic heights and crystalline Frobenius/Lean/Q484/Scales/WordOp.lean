import Q484.Scales.Absorption
import Q484.Scales.PhysicalLimit

namespace Q484.Scales
open Filter

set_option maxHeartbeats 800000 in
theorem PaperScale.word_op {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    (a : ℝ) {c C : ℝ} (hc : c < C) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let P := precision a (m i) (D i)
      let R := smoothR (m i)
      ∀ {n d : ℕ} {coeffMass : ℝ}, n+1 ≤ U →
        (d:ℝ) ≤ P*R^c → coeffMass ≤ (2:ℝ)^(P*R^c) →
        let size : ℕ := U^100 * ((0+1)*((n+2)*d)) + 1
        coeffMass * (max 1 (size:ℝ))^d ≤ (2:ℝ)^(P*R^C) := by
  filter_upwards [h.physical_limit hk, h.precision_square a c,
    h.m_top.eventually (eventually_ge_atTop 3),
    (h.U_R k 1 (sub_pos.mpr hc)).def (by norm_num : (0:ℝ) < 1/2)]
    with i hs hsquare hm hu
  intro U P R n d coeffMass hn hd hmass size
  obtain ⟨hu₀,hu₁,hu₂⟩ := hs
  change 1024 ≤ U at hu₀
  change U^500 ≤ m i at hu₁
  have hR : 0 < R := smoothR_pos _
  have hP : 0 ≤ P := by unfold P precision; positivity
  have hU : U ≤ m i := (Nat.le_self_pow (by decide : 500 ≠ 0) _).trans hu₁
  have ht : U^100 ≤ m i := (Nat.pow_le_pow_right (by omega : 0 < U)
    (by decide : 100 ≤ 500)).trans hu₁
  have hd' : d ≤ (m i)^2 := by exact_mod_cast hd.trans hsquare
  have hsize : size ≤ 2^U := by
    have hn' : n+2 ≤ (m i)^2 := by nlinarith
    have hu' : U^100 * ((n+2)*d) ≤ (m i)^5 := by
      refine (Nat.mul_le_mul ht (Nat.mul_le_mul hn' hd')).trans ?_
      exact le_of_eq (by ring)
    unfold size
    simp only [zero_add, one_mul]
    exact (Nat.succ_le_of_lt (hu'.trans_lt
      (pow_lt_pow_right₀ (by omega : 1 < m i) (by decide : 5 < 20)))).trans hu₂
  have hsize' : max 1 (size:ℝ) ≤ (2:ℝ)^(U:ℝ) := by
    rw [Real.rpow_natCast]
    exact max_le (one_le_pow₀ (by norm_num)) (by exact_mod_cast hsize)
  have hu' : (U:ℝ) ≤ 1/2 * R^(C-c) := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_pos (Real.rpow_pos_of_pos (smoothR_pos (m i)) (C-c))] using hu
  have hu'' : 1+(U:ℝ) ≤ R^(C-c) := by
    have : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
    linarith
  calc
    _ ≤ (2:ℝ)^(P*R^c) * ((2:ℝ)^(U:ℝ))^d :=
      mul_le_mul hmass (pow_le_pow_left₀ (by positivity) hsize' d)
        (by positivity) (by positivity)
    _ = (2:ℝ)^(P*R^c + (U:ℝ)*d) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),
        Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      calc
        _ ≤ P*R^c + (U:ℝ)*(P*R^c) := by gcongr
        _ = P*R^c * (1+(U:ℝ)) := by ring
        _ ≤ P*R^c * R^(C-c) := mul_le_mul_of_nonneg_left hu'' (by positivity)
        _ = _ := by rw [mul_assoc, ← Real.rpow_add hR, show c + (C-c) = C by ring]

end Q484.Scales



