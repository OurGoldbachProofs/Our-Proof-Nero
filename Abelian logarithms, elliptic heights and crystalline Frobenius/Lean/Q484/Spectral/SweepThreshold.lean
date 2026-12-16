import Q484.Spectral.PatternCost

namespace Q484.Spectral
open Real Filter Topology

private theorem sweepTangent (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) :
    -(x * log x) ≤ t - x - x * log t := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa using ht.le
  have hh := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos ht h)) h.le
  rw [Real.log_div ht.ne' h.ne', sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at hh
  linarith only [hh]

noncomputable def sweepSlope (t : ℝ) := (log (1-t) + log 2 - log t) / log 2

theorem sweepEntropyBound (x t z : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 < t) (hu : t ≤ 2/3) (hz : x ≤ z) :
    patternEntropy x ≤ patternEntropy t + (z-t)*sweepSlope t := by
  have h := sweepTangent x t hx.1 ht
  have k := sweepTangent (1-x) (1-t) (sub_nonneg.mpr hx.2) (by linarith)
  have hs : 0 ≤ log (1-t) + log 2 - log t := by
    rw [← Real.log_mul (by linarith : 1-t ≠ 0) (by norm_num)]
    exact sub_nonneg.mpr (Real.log_le_log ht (by linarith))
  unfold patternEntropy sweepSlope
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  field_simp
  linarith only [h, k, mul_nonneg (sub_nonneg.mpr hz) hs]

/-- Taking the lattice limit and then the mesh and error thresholds.
The coefficient of the mesh error can depend on the fixed thresholds. -/
theorem sweepThreshold (w M A L a b t : ℝ) (hl : 0 ≤ L) (hr : a+b ≤ 2/3)
    (ht : 0 < t) (hu : t ≤ 2/3)
    (bound : ∀ l u : ℝ, a < l → b < u → l+u < 1 →
      ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → ∃ err v : ℕ → ℝ,
        Tendsto err atTop (𝓝 0) ∧ ∀ᶠ R in atTop,
          v R ∈ Set.Icc (0:ℝ) 1 ∧ v R ≤ l+u ∧
          w ≤ M + (l+u)*A + L*patternEntropy (v R) + C*δ + err R) :
    w ≤ M + (a+b)*A + L*(patternEntropy t + (a+b-t)*sweepSlope t) := by
  have lim (x : ℝ) (hx : 0 < x) (hs : x < 1/6) :
      w ≤ M + (a+x+(b+x))*A + L*(patternEntropy t + (a+x+(b+x)-t)*sweepSlope t) := by
    obtain ⟨C, hc⟩ := bound (a+x) (b+x) (by linarith) (by linarith) (by linarith)
    have hδ (δ : ℝ) (hd : 0 < δ) :
        w ≤ M + (a+x+(b+x))*A + L*(patternEntropy t + (a+x+(b+x)-t)*sweepSlope t) + C*δ := by
      obtain ⟨err, v, he, hv⟩ := hc δ hd
      rw [← add_zero (M + _ + _ + C*δ)]
      apply ge_of_tendsto (tendsto_const_nhds.add he)
      filter_upwards [hv] with R h
      try dsimp
      linarith only [h.2.2, mul_le_mul_of_nonneg_left
        (sweepEntropyBound _ t _ h.1 ht hu h.2.1) hl]
    let g := fun δ : ℝ =>
      M + (a+x+(b+x))*A + L*(patternEntropy t + (a+x+(b+x)-t)*sweepSlope t) + C*δ
    have hg : Continuous g := by unfold g; fun_prop
    have h : w ≤ g 0 := by
      apply ge_of_tendsto (hg.continuousWithinAt (s := Set.Ioi 0) (x := 0))
      filter_upwards [self_mem_nhdsWithin] with δ hd
      exact hδ δ hd
    simpa [g] using h
  let f := fun x : ℝ => M + (a+x+(b+x))*A + L*(patternEntropy t + (a+x+(b+x)-t)*sweepSlope t)
  have hcont : Continuous f := by unfold f; fun_prop
  have h : w ≤ f 0 := by
    apply ge_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6))] with x hx hs
    exact lim x hx hs
  simpa [f] using h

theorem sweepEntropyLimit (w M A L a b : ℝ) (hn : 0 ≤ a+b) (hr : a+b ≤ 2/3)
    (hs : ∀ t : ℝ, 0 < t → t ≤ 2/3 →
       w ≤ M + (a+b)*A + L*(patternEntropy t + (a+b-t)*sweepSlope t)) :
    w ≤ M + (a+b)*A + L*patternEntropy (a+b) := by
  rcases hn.eq_or_lt with h | h
  · have hz : a+b = 0 := h.symm
    rw [hz] at hs ⊢
    let f := fun t : ℝ => M + 0*A + L*(-log (1-t)/log 2)
    have hf : ContinuousAt f 0 := by
      unfold f
      fun_prop (disch := norm_num)
    have hh : w ≤ f 0 := by
      apply ge_of_tendsto (hf.continuousWithinAt (s := Set.Ioi 0))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by norm_num : (0:ℝ) < 2/3))] with t ht hu
      refine (hs t ht (le_of_lt hu)).trans (le_of_eq ?_)
      unfold f patternEntropy sweepSlope
      have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
      field_simp
      ring
    simpa [f, patternEntropy] using hh
  · simpa using hs (a+b) h hr

end Q484.Spectral


