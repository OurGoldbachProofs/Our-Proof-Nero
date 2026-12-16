import Q484.Quant.Grid
import Q484.Quant.Node
import Q484.Quant.Anchor

namespace Q484.Quant
open Filter Q484.Main Q484.Readout Q484.Criterion MvPolynomial

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

/-- The threshold precedes the choice of polynomial, anchor, linear
functional, stopping space, nodes and trace comparison. -/
theorem uniform_grid {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (b : ι → ℂ)
    (k r D : ℕ) (anchors : Finset (ι → ℤ)) {c : ℂ} (hc : c ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2*n →
    ∀ (f : MvPolynomial ι ℤ), f.totalDegree ≤ r →
    (∀ t, |(f.coeff t : ℝ)| ≤ (m:ℝ)^D) →
    ∀ a ∈ anchors, eval a f ≠ 0 →
    ∀ Φ : PowerSpace ι k →L[ℂ] ℂ, ‖Φ‖ ≤ (m:ℝ)^D →
    (∀ z, Φ (sample k τ U z) = c * aeval z (MvPolynomial.map (algebraMap ℤ ℚ) f)) →
    ∀ W : Submodule ℂ (PowerSpace ι k),
    (∀ u : ι → ℂ, ∀ x ∈ W, tensorShear k u x ∈ W) →
    Metric.infDist (sample k τ U b) (W : Set _) ≤ ((2:ℝ)^(n^5))⁻¹ →
    ∀ (count : ℕ) (nodes : Fin count → ι → ℂ) (d : Option (Fin count) → ℂ),
    (∀ i, ‖nodes i‖ ≤ (m:ℝ)^D) → (∀ i, ‖d i‖ ≤ (m:ℝ)^D) →
    ∀ (fp : K) (T : TraceData fp W Φ d
      (fun i => aeval (Option.elim i (fun j => (a j : ℂ)) nodes)
        (MvPolynomial.map (algebraMap ℤ ℚ) f))
      (fun i => sample k τ U (Option.elim i (fun j => (a j : ℂ)) nodes)) none
      ((2:ℝ)^(m^4))⁻¹), ¬ TraceCongruences T := by
  obtain ⟨s,hs⟩ := node_growth_uniform k τ U b r D
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hs.and (anchors_uniform k τ U b anchors D (norm_pos_iff.mpr hc)))
  let e := s + D + 1
  filter_upwards [eventually_ge_atTop 32, eventually_ge_atTop e, eventually_ge_atTop N]
    with n hn he hn'
  intro m hnm hm f hr hf a ha hfa Φ hΦ read W stable close count nodes d hnodes hd fp T hT
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hD := pow_le_pow_right₀ h1 (show D ≤ e by unfold e; omega)
  have hs' := pow_le_pow_right₀ h1 (show s ≤ e by unfold e; omega)
  have hh : (m:ℝ) ≤ (m:ℝ)^e := by
    simpa using pow_le_pow_right₀ h1 (show 1 ≤ e by unfold e; omega)
  have ha1 : (1:ℝ) ≤ ‖aeval (fun i => (a i : ℂ))
      (MvPolynomial.map (algebraMap ℤ ℚ) f)‖ := by
    rw [rationalEvalAnchor, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hfa
  have hnz := norm_pos_iff.mp (zero_lt_one.trans_le ha1)
  obtain ⟨hg,hanchor⟩ := hN m (hn'.trans hnm)
  obtain ⟨hM,hph,hz,hmain,ht⟩ := hanchor a ha _ hh hD Φ hΦ
    (by rw [read, norm_mul]; exact le_mul_of_one_le_right (norm_nonneg _) ha1)
  refine quantitative_grid hτ U b _ a fp Φ c hnz read W stable hn hnm hm he close
    nodes d hph hz hmain (fun i => (hd i).trans hD) ?_ T hT
  intro i
  cases i with
  | none =>
    refine ⟨ht, ?_⟩
    simp only [Option.elim_none, div_self hnz, norm_one]
    exact hM
  | some j =>
    have hv := hg f hr hf a hfa _ (hnodes j)
    exact ⟨hv.1.trans hs', hv.2.trans hs'⟩

end Q484.Quant
