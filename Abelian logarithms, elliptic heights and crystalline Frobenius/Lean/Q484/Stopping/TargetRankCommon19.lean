import Mathlib

namespace Q484.Stopping

theorem target_rank_common19 {x : ℝ} (hx : 1 ≤ x) {c s J n d T : ℕ}
    (hJ : 0 < J) (hs : (s:ℝ) / c ≤ (x^19)⁻¹)
    (hbig : 4*⌈x⌉₊^19*n*d*T ≤ J) :
    ∃ r : ℕ, (r:ℝ) / c ≤ (x^19)⁻¹ ∧ s ≤ r ∧
      ∀ t : ℕ, J*t ≤ n*d*T*c → t ≤ r := by
  refine ⟨max s (n*d*T*c / J), ?_, le_max_left _ _, ?_⟩
  · rcases le_total (n*d*T*c / J) s with h | h
    · rwa [max_eq_left h]
    rw [max_eq_right h]
    have hx' : 0 < x := zero_lt_one.trans_le hx
    by_cases hc : c = 0
    · simp [hc]; positivity
    have hmul : ⌈x⌉₊^19 * (n*d*T*c / J) ≤ c := by
      have haux : (⌈x⌉₊^19 * (n*d*T*c / J))*J ≤ c*J := by
        calc
          _ = ⌈x⌉₊^19 * ((n*d*T*c / J) * J) := by ring
          _ ≤ ⌈x⌉₊^19 * (n*d*T*c) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
          _ ≤ c * (4*⌈x⌉₊^19*n*d*T) := by
            rw [show c * (4*⌈x⌉₊^19*n*d*T) = 4 * (⌈x⌉₊^19 * (n*d*T*c)) by ring]
            omega
          _ ≤ c*J := Nat.mul_le_mul_left _ hbig
      exact Nat.le_of_mul_le_mul_right haux hJ
    rw [div_le_iff₀ (by positivity : 0 < (c:ℝ)), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx'.le (Nat.le_ceil x) 19)
      (by positivity)).trans (by exact_mod_cast hmul)
  · intro t ht
    exact (Nat.le_div_iff_mul_le hJ |>.mpr (by rwa [mul_comm])).trans (le_max_right _ _)

end Q484.Stopping

