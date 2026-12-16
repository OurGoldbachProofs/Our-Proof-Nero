import Q484.Scales.PaperDefs

namespace Q484.Scales
open Filter

theorem grid_degree_succ {m n e : ℕ} (hm : 2 ≤ m) (hn : n ≤ m^e) :
    n + 1 ≤ m^(e+1) := by
  have hp : 1 ≤ m^e := one_le_pow₀ (by omega)
  rw [pow_succ]
  exact (show n + 1 ≤ m^e * 2 by omega).trans (Nat.mul_le_mul_left _ hm)

theorem grid_degree {m t n d u v w : ℕ} (hm : 2 ≤ m)
    (ht : t ≤ m^u) (hn : n ≤ m^v) (hd : d ≤ m^w) :
    t * ((n+1)*d) + 1 ≤ m^(u + (v + 1 + w) + 1) := by
  apply grid_degree_succ hm
  rw [pow_add, pow_add m (v+1)]
  exact Nat.mul_le_mul ht (Nat.mul_le_mul (grid_degree_succ hm hn) hd)

theorem grid_size {k : ℕ} (hk : 0 < k) (e : ℕ) :
    ∀ᶠ m : ℕ in atTop, m^e ≤ 2^(auxU k m) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop (((e : ℝ) + 1) * Real.log 2))] with m hm h
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hx : (e : ℝ) + 1 ≤ X m := (le_div_iff₀ h₂).mpr h
  have hx1 : 1 ≤ X m := by linarith [Nat.cast_nonneg (α := ℝ) e]
  have hxu : (e : ℝ) * X m ≤ (auxU k m : ℝ) := by
    calc
      _ ≤ X m * X m :=
        mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hx1)
      _ = X m ^ 2 := (sq _).symm
      _ ≤ X m ^ (10*k) := pow_le_pow_right₀ hx1 (by omega)
      _ ≤ _ := Nat.le_ceil _
  have hlog : Real.log ((m : ℝ)^e) ≤ Real.log ((2 : ℝ)^(auxU k m)) := by
    rw [Real.log_pow, Real.log_pow]
    unfold X Real.logb at hxu
    rw [← mul_div_assoc] at hxu
    exact (div_le_iff₀ h₂).mp hxu
  have hpow := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hpow
  exact_mod_cast hpow

theorem criterion_grid_budget {k : ℕ} (hk : 0 < k) (u v w dim : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ t n d : ℕ, t ≤ m^u → n ≤ m^v → d ≤ m^w →
      t * ((n+1)*d) + 1 ≤ m^(u + (v + 1 + w) + 1) ∧
      m^((u + (v + 1 + w) + 1) * dim) ≤ 2^(auxU k m) := by
  filter_upwards [eventually_ge_atTop 2, grid_size hk ((u + (v + 1 + w) + 1) * dim)]
    with m hm hs
  exact fun _ _ _ ht hn hd => ⟨grid_degree hm ht hn hd, hs⟩

end Q484.Scales
