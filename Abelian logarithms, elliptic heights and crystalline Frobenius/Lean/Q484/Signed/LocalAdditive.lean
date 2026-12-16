import Q484.Signed.SigmaPointUnique

namespace Q484.Signed
open Filter Topology PowerSeries

variable {K : Type*} [NontriviallyNormedField K] [CharZero K]
    {g : K → K} {l : K}

/-- Every integral multiple stays in the same ultrametric ball. The
differences along powers of p therefore have constant slope. -/
theorem local_additive_linear (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : HasDerivAt g l 0)
    (ha : ∀ᶠ z : K × K in 𝓝 0, g (z.1 + z.2) = g z.1 + g z.2) :
    ∀ᶠ x in 𝓝 (0 : K), g x = l * x := by
  letI : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have hn : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hp : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h0 : g 0 = 0 := by
    have h : g (0 + 0) = g 0 + g 0 := ha.self_of_nhds
    rw [zero_add] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp ha
  filter_upwards [Metric.ball_mem_nhds (0 : K) hr] with x hx
  by_cases hx0 : x = 0
  · simp [hx0, h0]
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hm (n : ℕ) : g ((n : K) * x) = (n : K) * g x := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have hy : ((n : K) * x, x) ∈ Metric.ball (0 : K × K) r := by
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
        refine ⟨?_, hx⟩
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
          (IsUltrametricDist.norm_natCast_le_one K n)) hx
      have he : g ((n : K) * x + x) = g ((n : K) * x) + g x := hb hy
      rw [Nat.cast_succ, add_mul, one_mul, he, ih, add_mul, one_mul]
  have he (n : ℕ) : g ((p : K)^n * x) = (p : K)^n * g x := by
    simpa using hm (p^n)
  have ht : Tendsto (fun n : ℕ => (p : K)^n * x) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
      mul_ne_zero (pow_ne_zero n hp) hx0⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).mul_const x
  have hs : Tendsto (fun _ : ℕ => g x / x) atTop (𝓝 l) := by
    refine (hd.tendsto_slope.comp ht).congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, slope_def_module, h0, sub_zero, he, smul_eq_mul]
    field_simp
  exact (div_eq_iff hx0).mp (tendsto_nhds_unique tendsto_const_nhds hs)

theorem sigma_hmap_of_additive (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K]
    {E E' : WeierstrassCurve K} {source target : PowerSeries K}
    {hsource : SigmaFormalChart E source} {htarget : SigmaFormalChart E' target}
    {f : E.toAffine.Point →+ E'.toAffine.Point}
    (hd : HasDerivAt g l 0)
    (ha : ∀ᶠ z : K × K in 𝓝 0, g (z.1 + z.2) = g z.1 + g z.2)
    (hf : ∀ᶠ x : K in 𝓝 0, x ≠ 0 → ∀ P, hsource.atPoint x P →
      htarget.atPoint (g x) (f P)) :
    ∀ᶠ x : K in 𝓝 0, x ≠ 0 → ∀ P, hsource.atPoint x P →
      htarget.atPoint (l * x) (f P) := by
  filter_upwards [local_additive_linear p hd ha, hf] with x hx h
  rwa [← hx]

end Q484.Signed
