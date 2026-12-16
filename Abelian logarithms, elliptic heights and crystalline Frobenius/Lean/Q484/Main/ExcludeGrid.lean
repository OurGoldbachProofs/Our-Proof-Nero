import Q484.Main.FourTests

namespace Q484.Main
open Q484.Readout Q484.Criterion Q484.Stopping Q484.Scales
open Module MvPolynomial Filter
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {k : ℕ}

theorem strict_complex_cut (F : Set (TensorWord ι k → ℤ)) (c : TensorWord ι k → ℚ)
    (h : finrank ℚ (equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c) :
      Submodule ℚ (TensorWord ι k → ℚ)) + 1 = finrank ℤ (integralSolutions F)) :
    equationSpace ℂ F ⊓ LinearMap.ker (continuousRationalFunctional ℂ c).toLinearMap <
      equationSpace ℂ F := by
  apply lt_of_le_of_ne inf_le_left
  intro heq
  have hle : equationSpace ℚ F ≤ LinearMap.ker (rationalFunctional ℚ c) := by
    intro x hx
    have hc : (fun i => (x i : ℂ)) ∈ equationSpace ℂ F := by
      rw [equationSpace_complexify]
      exact Submodule.subset_span ⟨x,hx,rfl⟩
    rw [← heq] at hc
    have hh : ∑ w, (c w : ℂ) * (x w : ℂ) = 0 := hc.2
    change (∑ w, c w * x w) = 0
    exact_mod_cast hh
  rw [inf_eq_left.mpr hle, rational_equation_rank] at h
  omega

theorem exclude_grid {K : Type} [Field K] {fp : K} (hz : fp = 0)
    {τ : ℂ} {U : Matrix ι ι ℂ} {f : MvPolynomial ι ℚ} {a : ι → ℤ}
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (F : Set (TensorWord ι k → ℤ)) (c : TensorWord ι k → ℚ)
    {bits m D L : ℕ} (hl : L ≤ m^D)
    (rank : finrank ℚ (equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c) :
      Submodule ℚ (TensorWord ι k → ℚ)) + 1 = finrank ℤ (integralSolutions F))
    (basis : HasJetBasis τ U f a (equationSpace ℚ F ⊓ LinearMap.ker
      (rationalFunctional ℚ c)) bits m D)
    (trace : TraceData fp (equationSpace ℂ F) (continuousRationalFunctional ℂ c)
      (fun _ : Option (ι → Fin L) => 1)
      (fun i => aeval (gridPoint a i) f) (gridJet k τ U f a) none ((2:ℝ)^(m^4))⁻¹) : False := by
  obtain ⟨n,B,_,approx⟩ := basis
  apply trace.exclude hz (strict_complex_cut F c rank)
  intro i
  obtain ⟨z,hz',he⟩ := approx L hl i
  refine ⟨z,?_,?_⟩
  · rw [rational_section_complexify]
    refine (Submodule.span_le.mpr ?_) hz'
    rintro _ ⟨j,rfl⟩
    apply Submodule.subset_span
    refine ⟨fun y => (((B j : TensorWord ι k → ℤ) y) : ℚ), (B j).property, ?_⟩
    funext y
    simp only [Rat.cast_intCast]
  · have hzero : gridJet k τ U f a (none : Option (ι → Fin L)) = 0 := by
      simp only [gridJet, jet_sample_transport]
      simp [gridPoint, div_self ha]
    rw [transformedSample, hzero, smul_zero, sub_zero, one_smul]
    exact he

end Q484.Main
