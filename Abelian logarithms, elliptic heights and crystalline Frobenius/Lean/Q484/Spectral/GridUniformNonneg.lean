import Q484.Spectral.GridUniformCost

namespace Q484.Spectral
open Real
open scoped Classical

theorem patternEntropy_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ patternEntropy x := by
  have h : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y * log y ≤ 0 :=
    fun _ hy hy' => mul_nonpos_of_nonneg_of_nonpos hy (Real.log_nonpos hy hy')
  unfold patternEntropy
  refine add_nonneg (div_nonneg (sub_nonneg.mpr ?_) (Real.log_nonneg (by norm_num))) hx.1
  exact (h x hx.1 hx.2).trans
    (neg_nonneg.mpr (h (1-x) (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1)))

theorem gridUniformCost_nonneg (r R : ℕ) (M A L l u C δ T : ℝ)
    (hR : 0 < R) (hM : 0 ≤ M) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hT : 0 ≤ T) :
    0 ≤ gridUniformCost r R M A L l u C δ T := by
  obtain ⟨q,hq⟩ := sweepProfiles_nonempty (C := Fin r → Fin R) (I := Fin (R^3)) hl hu
  let p : GridProfile r R l u := ⟨q,hq⟩
  letI : Nonempty (GridProfile r R l u) := ⟨p⟩
  unfold gridUniformCost
  refine add_nonneg (le_trans (b := gridAllowance r R M A L l u C δ p) ?_
    (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self p))) ?_
  · have he := patternEntropy_nonneg (gridValid r R l u hR p).1
    unfold gridAllowance
    positivity
  · refine mul_nonneg hT (div_nonneg (Real.log_nonneg ?_) (Real.log_nonneg (by norm_num)))
    exact_mod_cast (Fintype.card_pos (α := GridProfile r R l u))

end Q484.Spectral
