import Q484.Local.Incidence
import Q484.Scales.Paper

namespace Q484.Main
open Filter Q484.Scales

/-- One fixed exceptional count works for a polynomial number of tests.
The denominator q for a single bad event is a small power of N. -/
theorem simultaneous_test_budget {N L q a D c T : ℕ}
    (hq : 1 < q) (hN : N ≤ q^a) (hT : 3*T ≤ N^D)
    (hL : L^2 ≤ q) (hc : a*D*2 < c) :
    3 * (T * L.choose c) < q^c := by
  have h₁ : 3*T ≤ q^(a*D) :=
    hT.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left hN D)
  have h₂ : (L.choose c)^2 ≤ q^c := by
    calc
      _ ≤ (L^c)^2 := Nat.pow_le_pow_left (Nat.choose_le_pow _ _) _
      _ = (L^2)^c := by rw [← pow_mul, Nat.mul_comm c, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left hL _
  have h₃ : (3 * (T * L.choose c))^2 < (q^c)^2 := by
    rw [← Nat.mul_assoc, mul_pow, sq (q^c)]
    refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ 2) h₂) ?_
    rw [← pow_mul]
    exact Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hq hc) (by positivity)
  exact lt_of_not_ge fun h => h₃.not_ge (Nat.pow_le_pow_left h 2)

/-- Integer rounding of the admissible rate costs only a fixed power. -/
theorem arch_rate_power (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℕ, 0 < a ∧ ∀ᶠ N : ℕ in atTop,
      let q := ⌊(N : ℝ)^ε⌋₊
      1 < q ∧ N ≤ q^a := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1 / ε)
  have h : 1 < ε * (d:ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hd
  have hd₀ : 0 < d := by
    exact_mod_cast (lt_trans (by positivity : 0 < 1 / ε) hd)
  refine ⟨2*d,by omega,?_⟩
  filter_upwards [eventually_ge_atTop 1, ((tendsto_rpow_atTop hε).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)] with N hN he
  intro q
  have hq : 2 ≤ q := Nat.le_floor (by push_cast; exact he)
  refine ⟨by omega,?_⟩
  have hup : (N:ℝ)^ε ≤ (q:ℝ)^2 := by
    have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
    have hfl : (N:ℝ)^ε < (q:ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith
  have hbound : (N:ℝ) ≤ (q:ℝ)^(2*d) := by
    calc
      _ = (N:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (N:ℝ)^(ε*(d:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h.le
      _ = ((N:ℝ)^ε)^d := Real.rpow_mul_natCast (by positivity) _ _
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hup d
  exact_mod_cast hbound

end Q484.Main
