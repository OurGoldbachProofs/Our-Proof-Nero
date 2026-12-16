import Q484.Mixed.LogSmall
import Q484.Mixed.PowerDisk
import Q484.Geometry.LocalNorm

namespace Q484.Mixed
open NormedSpace

theorem NormalizedLog.kill_iff {K F : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F] [CompleteSpace F]
    {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] F] [IsScalarTower ℚ ℚ_[p] F]
    {embed : K →+* F} {f : Kˣ →* Multiplicative F}
    (h : NormalizedLog p embed f) (u : Kˣ) (hu : (u : K) = p) (x : Kˣ) :
    f x = 1 ↔ ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, x ^ n = u ^ z := by
  have hfu := h.kill u hu
  constructor
  · intro hx
    obtain ⟨ε, hε, hs⟩ := h.small (V := Set.univ) Filter.univ_mem
    obtain ⟨n, hn, z, hz⟩ := powerDisk ℚ_[p] hp.out
      (Q484.Geometry.local_norm p F).2.2.1 embed x ε hε
    have hd : ‖embed ((x ^ n / u ^ z : Kˣ) : K) - 1‖ < ε := by
      simpa only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
        Units.val_zpow_eq_zpow_val, hu, map_div₀, map_pow, map_zpow₀, map_natCast] using hz
    have he := (hs _ hd).2
    rw [map_div, map_pow, map_zpow, hx, hfu, one_pow, one_zpow, div_one] at he
    change exp (0 : F) = _ at he
    rw [exp_zero] at he
    refine ⟨n, hn, z, div_eq_one.mp ?_⟩
    apply Units.ext
    apply embed.injective
    exact he.symm.trans (map_one embed).symm
  · rintro ⟨n, hn, z, hz⟩
    have he := congrArg f hz
    rw [map_pow, map_zpow, hfu, one_zpow] at he
    apply Multiplicative.toAdd.injective
    change (f x).toAdd = 0
    have ht : n • (f x).toAdd = 0 := congrArg Multiplicative.toAdd he
    rw [nsmul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

end Q484.Mixed
