import Q484.Mixed.AnalyticDisk
import Q484.Mixed.DivisionDisk
import Q484.Mixed.LogKernel

namespace Q484.Mixed

open Filter Topology NormedSpace

private theorem nat_mem_field {F : Type*} [Field F] (S : Subfield F) (n : ℕ) :
    (n : F) ∈ S := by
  induction n with
  | zero => simpa using S.zero_mem
  | succ n ih => rw [Nat.cast_succ]; exact S.add_mem ih S.one_mem

variable {L : Type*} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
  [IsUltrametricDist L] {p : ℕ}

/-- Recover the exponent as the derivative along the powers of p. -/
theorem exp_power_limit (hp : p.Prime) (hsmall : ‖(p : L)‖ < 1)
    {w : L} (hw : ‖w‖ₑ < (expSeries L L).radius) :
    Tendsto (fun n : ℕ => ((exp w) ^ (p ^ n : ℕ) - 1) / (p : L) ^ n)
      atTop (𝓝 w) := by
  have ht : Tendsto (fun n : ℕ => (p : L) ^ n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one hsmall,
      Eventually.of_forall fun n => pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero)⟩
  have hd : HasDerivAt (fun z : L => exp (z * w)) w 0 := by
    have hg : HasDerivAt (fun z : L => z * w) w 0 := by
      simpa only [one_mul] using (hasDerivAt_id' (0 : L)).mul_const w
    have he : HasDerivAt exp (1 : L) ((0 : L) * w) := by
      rw [zero_mul]
      exact hasDerivAt_exp_zero_of_radius_pos (expSeries_radius_pos_prime hp hsmall)
    simpa only [Function.comp_def, one_mul, mul_one] using he.comp (0 : L) hg
  have hpow (m : ℕ) : exp w ^ m = exp ((m : L) * w) := by
    let d : expDisk hp hsmall := ⟨w, hw⟩
    have h := diskExp_pow (analyticDiskExp _ (expDisk_bound hp hsmall)) d m
    rw [← nsmul_eq_mul]
    exact congrArg (fun u : Lˣ => (u : L)) h
  refine (hd.tendsto_slope.comp ht).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, slope_def_module, zero_mul, exp_zero, sub_zero,
    smul_eq_mul, hpow, Nat.cast_pow, div_eq_mul_inv]
  exact mul_comm _ _

/-- A closed subfield containing a sufficiently small exponential also
contains its logarithm. The field need not contain an a priori logarithm map. -/
theorem mem_closed_subfield_of_exp (hp : p.Prime) (hsmall : ‖(p : L)‖ < 1)
    (S : Subfield L) (hS : IsClosed (S : Set L)) {w : L}
    (hw : ‖w‖ₑ < (expSeries L L).radius) (he : exp w ∈ S) : w ∈ S := by
  apply hS.mem_of_tendsto (exp_power_limit hp hsmall hw)
  exact Eventually.of_forall fun n => S.div_mem
    (S.sub_mem (S.pow_mem he (p ^ n)) S.one_mem) (S.pow_mem (nat_mem_field S p) n)

theorem NormalizedLog.mem_closed_subfield {K F : Type} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [NontriviallyNormedField F] [CharZero F]
    [IsUltrametricDist F] [CompleteSpace F] {p : ℕ} [hp : Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] [IsScalarTower ℚ ℚ_[p] F]
    {embed : K →+* F} {f : Kˣ →* Multiplicative F}
    (h : NormalizedLog p embed f) (S : Subfield F) (hS : IsClosed (S : Set F))
    (base : ∀ a : K, embed a ∈ S) (x : Kˣ) : (f x).toAdd ∈ S := by
  have hsmall := (Q484.Geometry.local_norm p F).2.2.1
  obtain ⟨ε, hε, hs⟩ := h.small (Metric.eball_mem_nhds (0 : F)
    (expSeries_radius_pos_prime hp.out hsmall))
  obtain ⟨n, hn, z, hz⟩ := powerDisk ℚ_[p] hp.out hsmall embed x ε hε
  let u : Kˣ := Units.mk0 (p : K) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hu : (u : K) = p := rfl
  have hd : ‖embed ((x ^ n / u ^ z : Kˣ) : K) - 1‖ < ε := by
    simpa only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      Units.val_zpow_eq_zpow_val, hu, map_div₀, map_pow, map_zpow₀, map_natCast] using hz
  obtain ⟨hw, he⟩ := hs _ hd
  rw [Metric.mem_eball, edist_zero_right] at hw
  have hm := mem_closed_subfield_of_exp hp.out hsmall S hS hw (by rw [he]; exact base _)
  rw [map_div, map_pow, map_zpow, h.kill u hu, one_zpow, div_one] at hm
  change n • (f x).toAdd ∈ S at hm
  rw [nsmul_eq_mul] at hm
  have hv := S.div_mem hm (nat_mem_field S n)
  rwa [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at hv

end Q484.Mixed
