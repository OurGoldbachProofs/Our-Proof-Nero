import Q484.Mixed.Dominant
import Q484.Mixed.RationalNorm

open Polynomial

namespace Q484.Mixed

variable {F : Type*} [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]

theorem algebraic_norm_power {p : ℕ} (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    {x : F} (hx : x ≠ 0) (ha : IsAlgebraic ℚ x) :
    ∃ e : ℕ, 0 < e ∧ ∃ v : ℤ, ‖x‖ ^ e = ‖(p : F)‖ ^ v := by
  obtain ⟨f, hne, hf⟩ := ha
  let y (i : ℕ) := (f.coeff i : F) * x ^ i
  have hs : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    exact hne
  have hsum : ∑ i ∈ f.support, y i = 0 := by
    rw [aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hf
    simpa [y] using hf
  have nz (i : ℕ) (hi : i ∈ f.support) : y i ≠ 0 :=
    mul_ne_zero (Rat.cast_ne_zero.mpr (mem_support_iff.mp hi)) (pow_ne_zero i hx)
  obtain ⟨i, hi, j, hj, hneij, he⟩ :=
    exists_equal_norm_of_sum_eq_zero f.support y hs hsum nz
  suffices h : ∀ a ∈ f.support, ∀ b ∈ f.support, a < b → ‖y a‖ = ‖y b‖ →
      ∃ e : ℕ, 0 < e ∧ ∃ v : ℤ, ‖x‖ ^ e = ‖(p : F)‖ ^ v by
    rcases lt_or_gt_of_ne hneij with hlt | hgt
    · exact h i hi j hj hlt he
    · exact h j hj i hi hgt he.symm
  intro a ha b hb hlt h
  obtain ⟨u, hu⟩ := ratCast_norm_eq_zpow hp hsmall (f.coeff a) (mem_support_iff.mp ha)
  obtain ⟨v, hv⟩ := ratCast_norm_eq_zpow hp hsmall (f.coeff b) (mem_support_iff.mp hb)
  refine ⟨b - a, Nat.sub_pos_of_lt hlt, u - v, ?_⟩
  have np : ‖(p : F)‖ ≠ 0 := norm_ne_zero_iff.mpr (by exact_mod_cast hp.ne_zero)
  simp only [y, norm_mul, norm_pow, hu, hv] at h
  rw [zpow_sub₀ np, eq_div_iff (zpow_ne_zero _ np)]
  apply mul_right_cancel₀ (pow_ne_zero a (norm_ne_zero_iff.mpr hx))
  rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hlt.le, mul_comm, h]

end Q484.Mixed
