import Q484.Scales.ULimit
namespace Q484.MovingCompare

private theorem degree_bound {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x + y * (x+x*(x+x)+x) ≤ 8 * y * x^2 := by
  have hxx : x ≤ x^2 := by nlinarith
  have hx' : x ≤ y * x^2 := hxx.trans (Nat.le_mul_of_pos_left _ hy)
  have hy' := Nat.mul_le_mul_left y hxx
  nlinarith only [hx',hy']

set_option maxRecDepth 4096 in
theorem network_degree {s t a u : ℕ} (hu : 106 ≤ u)
    (hs : (s : ℝ) ≤ u) (ht : (t : ℝ) = (u : ℝ)^100)
    (ha : a ≤ 2^u) : a+t*(a+s*(a+a)+a) ≤ 2^(u^2) := by
  have hsu : s ≤ u := by exact_mod_cast hs
  have hpow : u ≤ 2^u := (Nat.lt_two_pow_self).le
  have ht' : t = u^100 := by exact_mod_cast ht
  have ht2 : t ≤ 2^(u*100) := by
    rw [ht', pow_mul]
    exact Nat.pow_le_pow_left hpow _
  have hs2 := hsu.trans hpow
  calc
    _ ≤ 2^u+2^(u*100)*(2^u+2^u*(2^u+2^u)+2^u) :=
      Nat.add_le_add ha (Nat.mul_le_mul ht2 (Nat.add_le_add
        (Nat.add_le_add ha (Nat.mul_le_mul hs2 (Nat.add_le_add ha ha))) ha))
    _ ≤ 8 * 2^(u*100) * (2^u)^2 := degree_bound (one_le_pow₀ (by decide)) (one_le_pow₀ (by decide))
    _ = 2^(3+u*100+u*2) := by rw [pow_add, pow_add, pow_mul 2 u 2]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith only [hu])

end Q484.MovingCompare

