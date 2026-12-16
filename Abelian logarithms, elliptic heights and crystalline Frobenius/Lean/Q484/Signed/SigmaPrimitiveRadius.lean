import Q484.Signed.SigmaBernardiSeries

namespace Q484.Signed

open PowerSeries

variable (p : ℕ) [Fact p.Prime] {L : Type*} [NormedField L]
  [CharZero L] [alg : NormedAlgebra ℚ_[p] L]

include alg

private theorem bernardi_inverse_bound {n : ℕ} (hn : 0 < n) :
    ‖(n : L)⁻¹‖ ≤ (2 : ℝ) ^ n := by
  have he : ‖(n : L)‖ = ‖(n : ℚ_[p])‖ := by
    simpa only [map_natCast] using (norm_algebraMap' L (n : ℚ_[p]))
  rw [norm_inv, he, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn.ne'),
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  have hdiv : p ^ multiplicity p n ∣ n := (multiplicity_dvd_iff_le hn.ne').mpr le_rfl
  exact_mod_cast (Nat.le_of_dvd hn hdiv).trans (Nat.lt_two_pow_self (n := n)).le

private theorem bernardi_one_primitive {x : PowerSeries L} {A B : ℝ}
    (ha : 0 < A) (hb : 1 ≤ B) (hx : ∀ n, ‖coeff n x‖ ≤ A * B ^ n) :
    ∀ n, ‖coeff n (bernardiPrimitive x)‖ ≤ A * (2 * B) ^ n := by
  intro n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff, ha.le]
  | succ n =>
    rw [bernardiPrimitive, coeff_mk]
    change ‖coeff n x / ((n : L) + 1)‖ ≤ _
    rw [← Nat.cast_succ, div_eq_mul_inv, norm_mul]
    have hi := bernardi_inverse_bound p (L := L) (Nat.succ_pos n)
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one hb
    calc
      _ ≤ A * B ^ n * (2 : ℝ) ^ (n+1) :=
        mul_le_mul (hx n) hi (norm_nonneg _) (by positivity)
      _ ≤ A * B ^ (n+1) * (2 : ℝ) ^ (n+1) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (Nat.le_succ n)) ha.le)
          (by positivity)
      _ = _ := by rw [mul_pow]; ring

/-- Two integrations in the Bernardi series increase a geometric
coefficient bound by at most a factor four in its exponential base. -/
theorem bernardi_primitive_radius {x : PowerSeries L} {A B : ℝ}
    (hx : ∀ n, ‖coeff n x‖ ≤ A * B ^ n) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ n,
      ‖coeff n (bernardiPrimitive (bernardiPrimitive (-x)))‖ ≤ C * D ^ n := by
  have ha : 0 < |A| + 1 := by positivity
  have hb : 1 ≤ |B| + 1 := by linarith [abs_nonneg B]
  have h (n : ℕ) : ‖coeff n (-x)‖ ≤ (|A| + 1) * (|B| + 1) ^ n := by
    rw [map_neg, norm_neg]
    refine (hx n).trans ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (abs_nonneg B) (by linarith) n)
      (by positivity) ha.le
  refine ⟨|A| + 1, 2 * (2 * (|B| + 1)), ha, by positivity, ?_⟩
  exact bernardi_one_primitive p ha (by linarith : 1 ≤ 2 * (|B| + 1))
    (bernardi_one_primitive p ha hb h)

end Q484.Signed
