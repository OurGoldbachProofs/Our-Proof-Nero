import Mathlib

namespace Q484.Compression

theorem condition_budget {P m f : ℕ} {E : ℝ}
    (hP : 4 ≤ P) (hm : m ≤ P^2) (hf : f ≤ P) (hE : 10 ≤ E) :
    ((P^4+f*(P^4+(P^4+1+(P^4+2)+P^4)*m)+P^4 : ℕ) : ℝ) ≤ (P:ℝ)^E := by
  have h : P^4+f*(P^4+(P^4+1+(P^4+2)+P^4)*m)+P^4 ≤ P^10 := by
    have hp : 1 ≤ P := by omega
    have hpow (i j : ℕ) (hij : i ≤ j) : P^i ≤ P^j := Nat.pow_le_pow_right hp hij
    calc
      _ ≤ P^4 + P * (P^4 + (P^4+1+(P^4+2)+P^4)*P^2) + P^4 := by gcongr
      _ = 2*P^4 + P^5 + 3*P^7 + 3*P^3 := by ring
      _ ≤ 9 * P^7 := by
        have := hpow 4 7 (by decide)
        have := hpow 5 7 (by decide)
        have := hpow 3 7 (by decide)
        omega
      _ ≤ P^3 * P^7 := by
        apply Nat.mul_le_mul_right
        exact le_trans (show 9 ≤ 4^3 by decide) (Nat.pow_le_pow_left hP 3)
      _ = P^10 := by ring
  calc
    _ ≤ (P : ℝ)^ (10 : ℕ) := by exact_mod_cast h
    _ = (P : ℝ)^ (10 : ℝ) := by
      simpa using (Real.rpow_natCast (P : ℝ) 10).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ P by omega)) hE

end Q484.Compression
