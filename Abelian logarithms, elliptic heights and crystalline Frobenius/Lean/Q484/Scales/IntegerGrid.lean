import Q484.Scales.Absorption

namespace Q484.Scales.PaperScale
open Filter
variable {m D : ℕ → ℕ} (h : PaperScale m D)
include h

/-- A single choice of integer nodes works eventually for each fixed exponent. -/
theorem sampling_grid (a c : ℝ) :
    ∀ᶠ i in atTop,
      precision a (m i) (D i) * smoothR (m i)^c < ((m i^2+1 : ℕ) : ℝ) ∧
      ∃ g : Fin (m i^2+1) → ℤ, Function.Injective g ∧ ∀ j, |g j| ≤ (m i : ℤ)^2 := by
  filter_upwards [h.precision_square a c] with i hi
  refine ⟨hi.trans_lt ?_, fun j => (j.val:ℤ), ?_, ?_⟩
  · push_cast
    linarith
  · intro x y he
    exact Fin.ext (Int.natCast_inj.mp he)
  · intro j
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (Nat.le_of_lt_succ j.isLt)

theorem shifted_precision (a c : ℝ) :
    ∀ᶠ i in atTop, ⌈precision a (m i) (D i) * smoothR (m i)^c⌉₊ + 1 ≤ m i^3 := by
  filter_upwards [h.precision_square a c, h.m_top.eventually (eventually_ge_atTop 2)]
    with i hi hm
  have hu : ⌈precision a (m i) (D i) * smoothR (m i)^c⌉₊ ≤ m i^2 :=
    Nat.ceil_le.mpr (by simpa only [Nat.cast_pow] using hi)
  have hm' : 1 ≤ m i ^ 2 := one_le_pow₀ (by omega)
  rw [pow_succ (m i) 2]
  have := Nat.mul_le_mul_left (m i^2) hm
  omega

end Q484.Scales.PaperScale
