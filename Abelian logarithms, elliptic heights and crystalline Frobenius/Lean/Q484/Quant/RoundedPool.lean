import Q484.Stopping.Choice

namespace Q484.Quant
open Q484.Stopping

/-- The interval is open on the left. Taking the floor in the prime pool
therefore gives both the ceiling lower bound and the real upper bound. -/
theorem rounded_pool {t : ℝ} {d p y q : ℕ} {bad : Finset ℕ}
    (ht : 0 ≤ t) (hd : 0 < d) (hb : max p (2 * y) * d ≤ ⌊t⌋₊)
    (hq : q ∈ conditioningPool ⌊t⌋₊ d bad) :
    q.Prime ∧ q ∉ bad ∧ p < q ∧ (∀ l : ℕ, l ≤ 2 * y → l < q) ∧
    ⌈t⌉₊ ≤ q * d ∧ q * d ≤ 2 * ⌈t⌉₊ ∧ t ≤ ((q*d:ℕ):ℝ) ∧
      ((q*d:ℕ):ℝ) ≤ 2 * t := by
  obtain ⟨hp,hgood,hpq,hw,_,hupper⟩ := conditioningPool_spec hd hb hq
  have hl := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1).1
  have hstrict : ⌊t⌋₊ < q * d := (Nat.div_lt_iff_lt_mul hd).mp hl
  have hlow : t ≤ ((q*d:ℕ):ℝ) := by
    have hcast : (⌊t⌋₊:ℝ) + 1 ≤ ((q*d:ℕ):ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hstrict)
    exact (Nat.lt_floor_add_one t).le.trans hcast
  have hu : ((q*d:ℕ):ℝ) ≤ 2 * t := by
    have ha : ((q*d:ℕ):ℝ) ≤ 2 * (⌊t⌋₊:ℝ) := by exact_mod_cast hupper
    exact ha.trans (mul_le_mul_of_nonneg_left (Nat.floor_le ht) (by norm_num))
  refine ⟨hp,hgood,hpq,hw,Nat.ceil_le.mpr hlow,?_,hlow,hu⟩
  exact hupper.trans (Nat.mul_le_mul_left _ (Nat.cast_le.mp
    ((Nat.floor_le ht).trans (Nat.le_ceil t))))

end Q484.Quant

