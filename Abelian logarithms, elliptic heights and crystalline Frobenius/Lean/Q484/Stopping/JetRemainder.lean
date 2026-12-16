import Mathlib

namespace Q484.Stopping

theorem jet_remainder (c k B : ℕ) (hb : c*k ≤ 1+B) :
    c*((1+B)^k-B^k) ≤ (1+B)^k := by
  have h (n : ℕ) : (1+B)*((1+B)^n-B^n) ≤ n*(1+B)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : (1+B)^(n+1)-B^(n+1) = (1+B)^n + B*((1+B)^n-B^n) := by
        have hp := Nat.pow_le_pow_left (show B ≤ 1+B by omega) n
        rw [pow_succ', pow_succ', add_mul, one_mul, Nat.mul_sub]
        have := Nat.mul_le_mul_left B hp
        omega
      rw [he, mul_add, mul_left_comm (1+B) B]
      calc
        _ ≤ (1+B)*(1+B)^n + B*(n*(1+B)^n) := Nat.add_le_add_left (Nat.mul_le_mul_left B ih) _
        _ ≤ (1+B)*(1+B)^n + (1+B)*(n*(1+B)^n) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        _ = _ := by rw [pow_succ']; ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 1+B by omega)
  rw [mul_left_comm (1+B) c]
  refine (Nat.mul_le_mul_left c (h k)).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hb

end Q484.Stopping
