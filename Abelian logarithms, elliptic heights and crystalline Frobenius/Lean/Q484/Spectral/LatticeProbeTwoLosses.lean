import Q484.Spectral.LatticeProbeLimit

namespace Q484.Spectral
open Filter Topology
open scoped Classical

theorem gridUniformCost_mono {r R : ℕ} {M A L l u C C' δ T : ℝ}
    (hl : 0 ≤ l) (hu : 0 ≤ u) (hδ : 0 ≤ δ) (hc : C ≤ C') :
    gridUniformCost r R M A L l u C δ T ≤ gridUniformCost r R M A L l u C' δ T := by
  unfold gridUniformCost
  refine add_le_add ?_ le_rfl
  apply csSup_le
  · obtain ⟨p,hp⟩ := sweepProfiles_nonempty (C := Fin r → Fin R) (I := Fin (R^3)) hl hu
    exact ⟨_, ⟨⟨p,hp⟩, rfl⟩⟩
  rintro _ ⟨p,rfl⟩
  refine le_trans ?_ (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self p))
  unfold gridAllowance
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hδ))
    (by positivity)

theorem latticeProbeTwoLosses (w M A L a b : ℝ) (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : a+b ≤ 2/3)
    (grid : ∀ η : ℝ, 0 < η → ∃ W : ℝ, ∀ l u : ℝ, a < l → b < u → l+u < 1 →
      ∃ C B : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (r : ℕ) (T : ℝ) (flux loss : ℕ → ℝ), 0 ≤ T ∧
          Tendsto (fun R => loss R / (R : ℝ)^(r+2)) atTop (𝓝 0) ∧
          (∀ᶠ (R : ℕ) in atTop, (R : ℝ)^(r+2) * (w+3*W-B*δ) ≤ flux R) ∧
          (∀ᶠ (R : ℕ) in atTop, flux R ≤
            gridUniformCost r R (M+3*W+η) (A-M) (L+η) l u C δ T + loss R)) :
    (1-(a+b))*(w-M) ≤ (a+b)*(A-w) + L*patternEntropy (a+b) := by
  apply latticeProbeLimit w M A L a b hL ha hb hr
  intro η hη
  obtain ⟨W,hW⟩ := grid η hη
  refine ⟨W, ?_⟩
  intro l u hl hu hlu
  obtain ⟨C,B,hC,h⟩ := hW l u hl hu hlu
  refine ⟨max C B, hC.trans (le_max_left _ _), ?_⟩
  intro δ hδ
  obtain ⟨r,T,flux,loss,hT,small,mesh,boundary⟩ := h δ hδ
  refine ⟨r,T,flux,loss,hT,small,?_,?_⟩
  · filter_upwards [mesh] with R hR
    rw [← sub_le_iff_le_add, ← mul_sub]
    exact (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_right C B) hδ.le) _)
      (by positivity)).trans hR
  · filter_upwards [boundary] with R hR
    exact hR.trans (add_le_add (gridUniformCost_mono (ha.trans hl.le) (hb.trans hu.le)
      hδ.le (le_max_left C B)) le_rfl)

end Q484.Spectral


