import Q484.Scales.NodeRestLinear

namespace Q484.Stopping
open Q484.Scales

theorem node_spectator {k B m c C A P W W₂ D : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (hc : k*A + C*k + k*k*D ≤ c)
    (hp : P ≤ A*((1+B)^k-B^k)) (hw : W ≤ m^(C*(k*B)))
    (hcard : (m^k)^P * W * (m^k)^(k*(B*D)) = W₂ * (m^k)^k) :
    W₂ ≤ m^(c*((1+B)^k-B^k)) := by
  have hb := node_rest_linear hk B
  calc
    W₂ ≤ W₂ * (m^k)^k := Nat.le_mul_of_pos_right _ (by positivity)
    _ = (m^k)^P * W * (m^k)^(k*(B*D)) := hcard.symm
    _ ≤ (m^k)^P * m^(C*(k*B)) * (m^k)^(k*(B*D)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)
    _ = m^(k*P + C*(k*B) + k*(k*(B*D))) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ m^(c*((1+B)^k-B^k)) := by
      apply Nat.pow_le_pow_right hm
      refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
      rw [add_mul, add_mul, mul_assoc k A, mul_assoc C k,
        show k*(k*(B*D)) = k*k*D*B by ring]
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hp)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)))
        (Nat.mul_le_mul_left _ hb)

end Q484.Stopping
