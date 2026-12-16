import Mathlib

namespace Q484.Compression

theorem coset_triple {m x y z : ℝ} (hm : 4 ≤ m)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ux : x ≤ (2 : ℝ) ^ (m^3)) (uy : y ≤ (2 : ℝ) ^ (m^3))
    (uz : z ≤ (2 : ℝ) ^ (m^3)) :
    x * (y * z) ≤ (2 : ℝ) ^ (m^4) := by
  have hp : 0 < (2 : ℝ) ^ (m^3) := by positivity
  refine (mul_le_mul ux (mul_le_mul uy uz hz hp.le) (mul_nonneg hy hz) hp.le).trans ?_
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have ht : 0 ≤ m ^ 3 := pow_nonneg (by linarith) _
  nlinarith [mul_nonneg (show 0 ≤ m - 3 by linarith) ht]

theorem coset_triple_endpoints (Ω : Type*) [Fintype Ω] {m v bound a : ℝ}
    (hm : 4 ≤ m) (hv : 0 ≤ v) (hb : 0 ≤ bound) (ha : 0 ≤ a)
    (uΩ : (Fintype.card Ω : ℝ) ≤ (2 : ℝ) ^ (m^3))
    (uv : v ≤ (2 : ℝ) ^ (m^3)) (ub : bound ≤ (2 : ℝ) ^ (m^3))
    (ua : a ≤ (2 : ℝ) ^ (m^3)) :
    (Fintype.card Ω : ℝ) * (v * bound) ≤ (2 : ℝ) ^ (m^4) ∧
    (Fintype.card Ω : ℝ) * (bound * a) ≤ (2 : ℝ) ^ (m^4) :=
  ⟨coset_triple hm (Nat.cast_nonneg _) hv hb uΩ uv ub,
    coset_triple hm (Nat.cast_nonneg _) hb ha uΩ ub ua⟩

end Q484.Compression
