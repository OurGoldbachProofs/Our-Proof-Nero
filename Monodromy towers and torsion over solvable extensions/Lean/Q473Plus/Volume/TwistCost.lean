import Q473Plus.Volume.Loss
import Q473Plus.Volume.Polynomial

open Filter Topology Module
namespace Q473Plus.Volume

theorem fixed_member_error {r : ℕ} (p : Polynomial ℝ) (hdeg : p.natDegree ≤ r)
    {m : ℕ → ℝ} (hm : Tendsto m atTop atTop) (hp : ∀ k, 0 < m k) (factor : ℝ) :
    Tendsto (fun k => factor / (m k) ^ (r+1) * p.eval (m k)) atTop (𝓝 0) := by
  have ht := lowerTerms_tendsto_zero
    (fun j : Fin (r+1) => factor * p.coeff (r+1 - (j.val+1))) hm
  apply ht.congr'
  filter_upwards with k
  rw [boundary_polynomial_expansion p (hdeg.trans (Nat.le_succ r)),
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg),
    zero_mul, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hpow : m k ^ (r+1) = m k ^ (r+1-(j.val+1)) * m k ^ (j.val+1) := by
    rw [← pow_add, Nat.sub_add_cancel j.isLt]
  have hpos := hp k
  rw [hpow, inv_pow]
  field_simp

theorem fixed_member_rank {A B W : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (multiply : A →ₗ[ℂ] B) (restrict : B →ₗ[ℂ] W)
    (hinj : Function.Injective multiply)
    (hex : LinearMap.ker restrict ≤ LinearMap.range multiply) :
    finrank ℂ A ≤ finrank ℂ B ∧ finrank ℂ B ≤ finrank ℂ A + finrank ℂ W := by
  refine ⟨LinearMap.finrank_le_finrank_of_injective hinj, ?_⟩
  have hk := Submodule.finrank_mono hex
  have hr := (LinearMap.range restrict).finrank_le
  rw [LinearMap.finrank_range_of_inj hinj] at hk
  rw [← restrict.finrank_range_add_finrank_ker, add_comm]
  exact Nat.add_le_add hk hr

theorem fixed_twist_limits {a b c scale : ℕ → ℝ} {base : ℝ}
    (hb : Tendsto (fun k => scale k * b k) atTop (𝓝 base))
    (hs : ∀ k, 0 ≤ scale k)
    {e f : ℕ → ℝ}
    (he : Tendsto (fun k => scale k * e k) atTop (𝓝 0))
    (hf : Tendsto (fun k => scale k * f k) atTop (𝓝 0))
    (lo : ∀ᶠ k in atTop, a k ≤ b k ∧ b k ≤ a k + e k)
    (hi : ∀ᶠ k in atTop, b k ≤ c k ∧ c k ≤ b k + f k) :
    Tendsto (fun k => scale k * a k) atTop (𝓝 base) ∧
    Tendsto (fun k => scale k * c k) atTop (𝓝 base) := by
  have hl := hb.sub he
  have hu := hb.add hf
  rw [sub_zero] at hl
  rw [add_zero] at hu
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hb ?_ ?_
    · filter_upwards [lo] with k hk
      change scale k * b k - scale k * e k ≤ _
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hk.2) (hs k)
    · filter_upwards [lo] with k hk
      exact mul_le_mul_of_nonneg_left hk.1 (hs k)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hu ?_ ?_
    · filter_upwards [hi] with k hk
      exact mul_le_mul_of_nonneg_left hk.1 (hs k)
    · filter_upwards [hi] with k hk
      change _ ≤ scale k * b k + scale k * f k
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hk.2 (hs k)

end Q473Plus.Volume
