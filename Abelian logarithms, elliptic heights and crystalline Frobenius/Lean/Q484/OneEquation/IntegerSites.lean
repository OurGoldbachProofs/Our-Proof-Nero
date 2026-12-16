import Q484.OneEquation.CutScale

namespace Q484.OneEquation
open Filter Q484.Scales Q484.MovingCompare

theorem integerSites {m D : ℕ → ℕ} (scale : PaperScale m D) (d k : ℕ) (c : ℝ) :
    ∀ᶠ r in atTop,
      let size := ⌊(m r : ℝ)*(D r : ℝ)^(2*exponent d k)*smoothR (m r)^c⌋₊ + 1
      (m r : ℝ)*(D r : ℝ)^(2*exponent d k)*smoothR (m r)^c < size ∧
      Function.Injective (fun j : Fin size => (j.val : ℤ)) ∧
      ∀ j : Fin size, (j.val : ℤ).natAbs ≤ m r ^ 3 := by
  filter_upwards [cutScale scale d k c] with r hr
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hr
  have bound : (m r : ℝ)*(D r : ℝ)^(2*exponent d k)*smoothR (m r)^c ≤ (↑(m r ^ 3) : ℝ) := by
    by_contra! ht
    exact hr.not_gt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg ht))
  intro size
  refine ⟨?_,?_,?_⟩
  · unfold size
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  · intro a b h
    exact Fin.ext (Int.ofNat_inj.mp h)
  · intro j
    rw [Int.natAbs_natCast]
    exact (Nat.le_of_lt_succ j.isLt).trans (Nat.floor_le_of_le bound)

#print axioms integerSites
end Q484.OneEquation
