import Mathlib

namespace Q484.Crystal

/-- Subtracting three quadratic relations identifies the centralizer
without any dimension bound on the ambient algebra. -/
theorem quadratic_comm {K R : Type*} [Field K] [Algebra ℚ K] [Ring R] [Algebra ℚ R]
    (i : K →ₐ[ℚ] R) (x : K) (y : R)
    (hx : ∀ q : ℚ, x ≠ algebraMap ℚ K q) (hc : Commute (i x) y)
    (h₁ : ∃ a b : ℚ, i x ^ 2 = algebraMap ℚ R a * i x + algebraMap ℚ R b)
    (h₂ : ∃ a b : ℚ, y ^ 2 = algebraMap ℚ R a * y + algebraMap ℚ R b)
    (h₃ : ∃ a b : ℚ, (i x + y) ^ 2 =
      algebraMap ℚ R a * (i x + y) + algebraMap ℚ R b) :
    ∃ z : K, i z = y := by
  obtain ⟨a, b, ha⟩ := h₁
  obtain ⟨c, d, hb⟩ := h₂
  obtain ⟨e, f, he⟩ := h₃
  have hn : (2 : K) * x - algebraMap ℚ K (e - c) ≠ 0 := by
    intro h
    apply hx ((e - c) / 2)
    rw [map_div₀, map_ofNat]
    have ht : (2 : K) ≠ 0 := by
      have hi := (algebraMap ℚ K).injective.ne (show (2 : ℚ) ≠ 0 by norm_num)
      simpa using hi
    exact (eq_div_iff ht).mpr ((mul_comm x _).trans (sub_eq_zero.mp h))
  have hlin :
      i (2 * x - algebraMap ℚ K (e - c)) * y =
      i (algebraMap ℚ K (e - a) * x + algebraMap ℚ K (f - b - d)) := by
    simp only [map_sub, map_mul, map_add, map_ofNat, AlgHom.commutes]
    rw [pow_two, add_mul, mul_add, mul_add, ← pow_two, ← pow_two y, ← hc.eq,
      ha, hb, mul_add] at he
    rw [sub_mul, mul_assoc, two_mul, sub_mul, sub_mul]
    exact sub_eq_iff_eq_add.mpr (by
      apply add_left_cancel (a := algebraMap ℚ R a * i x + algebraMap ℚ R b +
        (algebraMap ℚ R c * y + algebraMap ℚ R d))
      calc
        _ = (algebraMap ℚ R a * i x + algebraMap ℚ R b + i x * y) +
            (i x * y + (algebraMap ℚ R c * y + algebraMap ℚ R d)) := by abel
        _ = _ := by rw [he]; abel)
  refine ⟨(2 * x - algebraMap ℚ K (e - c))⁻¹ *
    (algebraMap ℚ K (e - a) * x + algebraMap ℚ K (f - b - d)), ?_⟩
  rw [map_mul, ← hlin, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

end Q484.Crystal
