import Q484.Mixed.FiniteLocal
import Q484.Mixed.AlgebraicNorm

namespace Q484.Mixed

variable {K F : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]

/-- Scale a power into a prescribed open disk about one, with a signed
power of the rational prime as the only scaling factor. -/
theorem powerDisk (B : Type) [NontriviallyNormedField B] [CharZero B]
    [ProperSpace B] [NormedAlgebra B F] [IsScalarTower ℚ B F]
    {p : ℕ} (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    (embed : K →+* F) (x : Kˣ) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, ‖embed (x : K) ^ m / (p : F) ^ z - 1‖ < ε := by
  have ha (y : K) : IsAlgebraic ℚ (embed y) := by
    change IsAlgebraic ℚ (embed.toRatAlgHom y)
    rw [← mem_algebraicClosure_iff, map_mem_algebraicClosure_iff, mem_algebraicClosure_iff]
    exact Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨e, he, v, hv⟩ := algebraic_norm_power hp hsmall
    ((map_ne_zero_iff embed embed.injective).mpr x.ne_zero) (ha _)
  have hi : IsIntegral B (embed (x : K) ^ e / (p : F) ^ v) := by
    have h := ha ((x : K) ^ e / (p : K) ^ v)
    rw [map_div₀, map_pow, map_zpow₀, map_natCast] at h
    exact h.isIntegral.tower_top
  have hu : ‖embed (x : K) ^ e / (p : F) ^ v‖ = 1 := by
    rw [norm_div, norm_pow, norm_zpow, hv]
    exact div_self (zpow_ne_zero _ (norm_ne_zero_iff.mpr (by exact_mod_cast hp.ne_zero)))
  obtain ⟨k, hk, _, h⟩ := finite_local_unit_power B
    (fun _ : Unit => embed (x : K) ^ e / (p : F) ^ v)
    (fun _ => hi) (fun _ => hu) 1 Nat.one_pos ε hε
  refine ⟨e * k, Nat.mul_pos he hk, v * (k : ℤ), ?_⟩
  rw [pow_mul, zpow_mul, zpow_natCast, ← div_pow]
  exact h ()

end Q484.Mixed
