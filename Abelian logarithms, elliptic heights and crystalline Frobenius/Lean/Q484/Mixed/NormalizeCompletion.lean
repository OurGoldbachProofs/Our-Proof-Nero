import Q484.Mixed.FiniteLocal
import Q484.Mixed.NormalizeNumberField
import Q484.Mixed.Independence

namespace Q484.Mixed

variable {K F T : Type} [Field K] [NumberField K]
  [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F] [Fintype T]

/-- Normalize inside the original number field, with the smallness test
in any normed extension of the local field, including its completed
algebraic closure. -/
theorem normalize_in_completion (B : Type) [NontriviallyNormedField B] [CharZero B]
    [ProperSpace B] [NormedAlgebra B F] [IsScalarTower ℚ B F]
    {p : ℕ} (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    (embed : K →+* F) (logp : Kˣ →* Multiplicative F)
    (u : Kˣ) (hu : (u : K) = p) (hlog : logp u = 1) (a : T → Kˣ)
    (hind : independentModP u a)
    (d : ℕ) (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) :
    ∃ e : ℕ, 0 < e ∧ ∃ v : T → ℤ, (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
    (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
    ∃ k : ℕ, 0 < k ∧ d ∣ k ∧ ∀ i,
      ‖embed ((a i ^ e / u ^ v i : Kˣ) : K) ^ k - 1‖ < ε ∧
      logp ((a i ^ e / u ^ v i) ^ k) = (logp (a i)) ^ (e * k) := by
  have ha (x : K) : IsAlgebraic ℚ (embed x) := by
    change IsAlgebraic ℚ (embed.toRatAlgHom x)
    rw [← mem_algebraicClosure_iff, map_mem_algebraicClosure_iff, mem_algebraicClosure_iff]
    exact Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨e, he, v, hv⟩ := common_norm_scale (fun i => ‖embed (a i : K)‖) ‖(p : F)‖
    (fun i => algebraic_norm_power hp hsmall
      ((map_ne_zero_iff embed embed.injective).mpr (a i).ne_zero) (ha _))
  refine ⟨e, he, v, fun i => Subgroup.mem_zpowers_iff.mpr ⟨_, rfl⟩, ?_, ?_⟩
  · intro m hm
    have H := (independentModP_iff u a).mp hind (fun i => (e : ℤ) * m i) (by
      simpa only [zpow_mul, zpow_natCast] using hm)
    funext i
    exact (mul_eq_zero.mp (show (e : ℤ) * m i = 0 from congrFun H i)).resolve_left
      (by exact_mod_cast he.ne')
  · have unit (i : T) : ‖embed ((a i ^ e / u ^ v i : Kˣ) : K)‖ = 1 := by
      have nz : ‖(p : F)‖ ≠ 0 := norm_ne_zero_iff.mpr (by exact_mod_cast hp.ne_zero)
      simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val,
        hu, map_natCast, map_div₀, map_pow, map_zpow₀, norm_div, norm_pow, norm_zpow, hv]
      exact div_self (zpow_ne_zero _ nz)
    obtain ⟨k, hk, hk', close⟩ := finite_local_unit_power B _
      (fun i => (ha ((a i ^ e / u ^ v i : Kˣ) : K)).isIntegral.tower_top) unit d hd ε hε
    refine ⟨k, hk, hk', fun i => ⟨close i, ?_⟩⟩
    rw [map_pow, map_div, map_pow, map_zpow, hlog, one_zpow, div_one, pow_mul]

end Q484.Mixed

