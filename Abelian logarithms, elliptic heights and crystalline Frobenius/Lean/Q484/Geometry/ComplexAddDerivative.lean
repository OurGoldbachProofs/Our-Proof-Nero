import Mathlib

namespace Q484.Geometry
open Filter Topology

variable {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup T] [NormedSpace ℂ T]

/-- On sufficiently short rays every dyadic difference quotient is
constant, so it agrees with the differential at the origin. -/
theorem complex_add_derivative {f : S → T} {u : S →L[ℂ] T}
    (hd : HasFDerivAt f u 0) (h0 : f 0 = 0)
    (ha : ∀ᶠ z : S × S in 𝓝 0, f (z.1 + z.2) = f z.1 + f z.2) :
    ∀ᶠ x in 𝓝 (0 : S), f x = u x := by
  have ht : Tendsto (fun y : S => (y, y)) (𝓝 0) (𝓝 (0 : S × S)) :=
    tendsto_id.prodMk_nhds tendsto_id
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ht.eventually ha)
  filter_upwards [Metric.ball_mem_nhds (0 : S) hr] with x hx
  let a : ℂ := 2⁻¹
  have hn : ‖a‖ < 1 := by norm_num [a, norm_inv]
  have hne : a ≠ 0 := by norm_num [a]
  have he (n : ℕ) : f ((a^n) • x) = (a^n) • f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hy : (a^(n+1)) • x ∈ Metric.ball (0 : S) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_pow]
        rw [Metric.mem_ball, dist_zero_right] at hx
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) hn.le)) hx
      have hh : ∀ y : S, a • y + a • y = y := by
        intro y
        rw [← add_smul, show a + a = 1 by unfold a; norm_num, one_smul]
      have h : f ((a^(n+1)) • x + (a^(n+1)) • x) =
          f ((a^(n+1)) • x) + f ((a^(n+1)) • x) := hball hy
      rw [pow_succ', mul_smul, hh, ih] at h
      rw [pow_succ', mul_smul, mul_smul, h, smul_add, ← add_smul,
        show a + a = 1 by unfold a; norm_num, one_smul]
  have hline : HasDerivAt (fun z : ℂ => z • x) x 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).smul_const x
  have hd' : HasFDerivAt f u ((0 : ℂ) • x) := by simpa using hd
  have hs := (hd'.comp_hasDerivAt (0 : ℂ) hline).tendsto_slope
  have hp : Tendsto (fun n : ℕ => a^n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn,
      Eventually.of_forall fun n => pow_ne_zero n hne⟩
  apply tendsto_nhds_unique (tendsto_const_nhds (f := atTop (α := ℕ)))
  refine (hs.comp hp).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, slope_def_module, zero_smul, h0, sub_zero, he,
    inv_smul_smul₀ (pow_ne_zero n hne)]

end Q484.Geometry
