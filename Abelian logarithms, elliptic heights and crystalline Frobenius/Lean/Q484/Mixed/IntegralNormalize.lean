import Q484.Mixed.Units
import Q484.Criterion.Mixed

namespace Q484.Mixed

variable {K F T : Type} [Field K] [NormedField F] [ProperSpace F] [Fintype T]

/-- Clearing the ramification index before normalization avoids enlarging
the ground field to choose rational powers of p. -/
theorem integral_normalization
    (embed : K →+* F) (logp : Kˣ →* Multiplicative F)
    (p : Kˣ) (hlog : logp p = 1) (a : T → Kˣ)
    (e : ℕ) (he : 0 < e) (v : T → ℤ)
    (weights : ∀ i, ‖embed (a i : K)‖ ^ e = ‖embed (p : K)‖ ^ v i)
    (tors powers : Subgroup Kˣ) (hp : p ∈ powers)
    (hind : ∀ m : T → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (d : ℕ) (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) :
    (∀ i, p ^ v i ∈ powers) ∧
    (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ tors ⊔ powers → m = 0) ∧
    ∃ k : ℕ, 0 < k ∧ d ∣ k ∧ ∀ i,
      ‖embed ((a i ^ e / p ^ v i : Kˣ) : K) ^ k - 1‖ < ε ∧
      logp ((a i ^ e / p ^ v i) ^ k) = (logp (a i)) ^ (e * k) := by
  refine ⟨fun i => powers.zpow_mem hp _, ?_, ?_⟩
  · intro m hm
    have H := hind (fun i => (e : ℤ) * m i) (by
      simpa only [zpow_mul, zpow_natCast] using hm)
    funext i
    exact (mul_eq_zero.mp (show (e : ℤ) * m i = 0 from congrFun H i)).resolve_left
      (by exact_mod_cast he.ne')
  · have unit (i : T) : ‖embed ((a i ^ e / p ^ v i : Kˣ) : K)‖ = 1 := by
      have nz := norm_ne_zero_iff.mpr (show embed (p : K) ≠ 0 from
        (map_ne_zero_iff embed embed.injective).mpr p.ne_zero)
      simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val,
        map_div₀, map_pow, map_zpow₀, norm_div, norm_pow, norm_zpow, weights]
      exact div_self (zpow_ne_zero _ nz)
    obtain ⟨k, hk, hk', close⟩ := exists_common_unit_power _ unit d hd ε hε
    refine ⟨k, hk, hk', fun i => ⟨close i, ?_⟩⟩
    rw [map_pow, map_div, map_pow, map_zpow, hlog, one_zpow, div_one, pow_mul]

end Q484.Mixed
