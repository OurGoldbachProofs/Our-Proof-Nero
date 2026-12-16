import Mathlib

namespace Q484.Scales

theorem coordinate_bits {U Z s n : ℕ} (hu : 1024 ≤ U) (hz : U^400 ≤ Z)
    (hs : s ≤ U) (hn : n ≤ U) :
    let M := 2*Z
    let T := U + (U/2+Z+1)*n + 1
    let P := (2*U+2*M+1)*U^3
    U + U*(s+1) + (M+1)*2 + (3*U+2*M+T+4)*s + 1 ≤ Z*U^6 ∧
    P+U+(2*U+2*M+T+1)+4 ≤ Z*U^6 ∧
    3*U+2*M+2*T+5 ≤ Z*U^6 := by
  intro M T P
  have h1 : 1 ≤ U := by omega
  have huz : U ≤ Z := by
    exact (show U ≤ U^400 by simpa using
      (Nat.pow_le_pow_right h1 (show 1 ≤ 400 by decide))).trans hz
  have h0 : Z ≤ Z*U := Nat.le_mul_of_pos_right _ h1
  have h2 : Z*U ≤ Z*U^2 := Nat.mul_le_mul_left _ (by
    simpa using Nat.pow_le_pow_right h1 (show 1 ≤ 2 by decide))
  have h3 : Z*U^2 ≤ Z*U^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (by decide))
  have h6 : 1024*(Z*U^3) ≤ Z*U^6 := by
    calc
      _ ≤ U*(Z*U^3) := Nat.mul_le_mul_right _ hu
      _ = Z*U^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (by decide))
  have ht : T ≤ 5*(Z*U) := by
    have h : (U/2+Z+1)*n ≤ 3*(Z*U) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul (by omega) hn
    unfold T
    omega
  have hm : M = 2*Z := rfl
  have hp : P ≤ 7*(Z*U^3) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (show 2*U+2*M+1 ≤ 7*Z by omega)
  have hw : (3*U+2*M+T+4)*s ≤ 16*(Z*U^2) := by
    calc
      _ ≤ (16*(Z*U))*U := Nat.mul_le_mul (by omega) hs
      _ = _ := by ring
  have ha : U*(s+1) ≤ 2*(Z*U) := by
    calc
      _ ≤ Z*(2*U) := Nat.mul_le_mul huz (by omega)
      _ = _ := by ring
  omega

end Q484.Scales
