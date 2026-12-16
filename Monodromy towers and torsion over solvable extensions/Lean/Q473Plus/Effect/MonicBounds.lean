import Q473Plus.Effect.IntegralHeight
namespace Q473Plus.Effect
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)

theorem integer_abs (z : ℤ) : v (z : K) ≤ (z.natAbs : ℝ) := by
  have h (n : ℕ) : v (n : K) ≤ (n : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      exact (v.add_le _ _).trans (by simpa using ih)
  obtain ⟨a,rfl|rfl⟩ := Int.eq_nat_or_neg z <;> simpa using h a

theorem monic_arch (x : K) (n : ℕ) (c : ℕ → ℤ)
    (h : x^(n+1) = ∑ i ∈ Finset.range (n+1), (c i : K)*x^i) :
    v x ≤ 1 + ∑ i ∈ Finset.range (n+1), ((c i).natAbs : ℝ) := by
  by_cases small : v x ≤ 1
  · exact small.trans (le_add_of_nonneg_right (by positivity))
  have hx := lt_of_not_ge small
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans hx) n)
  rw [← pow_succ',← v.map_pow,h,add_mul,one_mul,Finset.sum_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [v.map_mul,v.map_pow]
  exact mul_le_mul (integer_abs v _) (pow_le_pow_right₀ hx.le
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (by positivity) (by positivity)

theorem monic_fin (hv : IsNonarchimedean v) (x : K) (n : ℕ) (c : ℕ → ℤ)
    (h : x^(n+1) = ∑ i ∈ Finset.range (n+1), (c i : K)*x^i) : v x ≤ 1 := by
  by_contra! hx
  obtain ⟨i,hi,he⟩ := hv.finset_image_add_of_nonempty (fun j => (c j : K)*x^j)
    (Finset.nonempty_range_add_one (n := n))
  rw [← h,v.map_pow,v.map_mul,v.map_pow] at he
  have hc : v (c i : K) ≤ 1 := hv.apply_intCast_le_one (by simp) v.map_one v.map_neg
  exact (pow_lt_pow_right₀ hx (Finset.mem_range.mp hi)).not_ge
    (he.trans (mul_le_of_le_one_left (by positivity) hc))
end Q473Plus.Effect
