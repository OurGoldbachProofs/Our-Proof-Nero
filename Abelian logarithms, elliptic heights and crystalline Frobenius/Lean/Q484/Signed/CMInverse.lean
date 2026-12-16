import Mathlib

namespace Q484.Signed

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Both original coordinates are linear combinations over the base field. -/
theorem cm_inverse (a b c d : K) (hd : a*d-b*c ≠ 0) (x z y w : L)
    (hy : y = algebraMap K L a * x + algebraMap K L b * z)
    (hw : w = algebraMap K L c * x + algebraMap K L d * z) :
    ∀ s : Bool, ∃ u v : K, (if s then z else x) =
      algebraMap K L u * y + algebraMap K L v * w := by
  have h : algebraMap K L a * algebraMap K L d - algebraMap K L b * algebraMap K L c ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact fun e => hd ((algebraMap K L).injective (e.trans (map_zero _).symm))
  intro s
  cases s
  · refine ⟨d / (a*d-b*c), -b / (a*d-b*c), ?_⟩
    simp only [hy, hw, map_div₀, map_sub, map_mul, map_neg, Bool.false_eq_true, ite_false]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
    ring
  · refine ⟨-c / (a*d-b*c), a / (a*d-b*c), ?_⟩
    simp only [hy, hw, map_div₀, map_sub, map_mul, map_neg, ite_true]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
    ring

end Q484.Signed
