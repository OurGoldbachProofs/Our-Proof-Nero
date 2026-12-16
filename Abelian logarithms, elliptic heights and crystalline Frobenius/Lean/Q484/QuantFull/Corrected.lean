import Q484.Quant.Exclusion
import Q484.Readout.JetSample

namespace Q484.Quant
open Q484.Main Q484.Criterion Q484.Readout Q484.Stopping Filter MvPolynomial

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    {r u : ℕ} {E : ℝ} {z : ι → K}

noncomputable def QuantitativeInput.corrected (x : QuantitativeInput r u E z) (n : ℕ)
    (τ : ℂ) (U : Matrix ι ι ℂ) (y : ι → ℂ) :=
  let f := MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)
  let a := fun i => (x.a n i : ℂ)
  let k := Fintype.card ι * r
  tensorAction k (periodDiagonal τ U * jetMatrix y)
    (polyH k (pureCoordinates k) (jetMatrix y) (jetMatrix a)
      (jetDirection ι ℂ) (aeval y f) (aeval a f))

set_option maxHeartbeats 2400000 in
/-- Uniform kernel correction at all bounded nodes, with the same polynomial
and the same rational hyperplane as in the two frequency tests. -/
theorem QuantitativeInput.corrected_near (x : QuantitativeInput r u E z)
    {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (hu : U.det ≠ 0) (b : ι → ℂ) (B : ℕ) :
    let k := Fintype.card ι * r
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, N ≤ m → m ≤ 2*N →
    ∀ n, coeffHeight (x.f n) ≤ (m:ℝ) →
    ∀ W : Submodule ℂ (PowerSpace ι k),
    (∀ t : ι → ℂ, ∀ y ∈ W, tensorShear k t y ∈ W) →
    Metric.infDist (sample k τ U b) (W : Set _) ≤ ((2:ℝ)^(N^5))⁻¹ →
    ∀ y : ι → ℂ, ‖y‖ ≤ (m:ℝ)^B →
    Metric.infDist (x.corrected n τ U y)
      (↑(W ⊓ LinearMap.ker (integralForm ℂ (x.c n))) : Set _) ≤ ((2:ℝ)^(m^4))⁻¹ := by
  intro k
  let c := (x.D:ℂ) * U.det ^ r
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast x.hD.ne') (pow_ne_zero _ hu)
  obtain ⟨s,hs⟩ := node_growth_uniform k τ U b r (B+2)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    (hs.and (anchors_uniform k τ U b x.anchors (B+2) (norm_pos_iff.mpr hc)))
  let e := s+B+2
  filter_upwards [eventually_ge_atTop 32, eventually_ge_atTop e, eventually_ge_atTop N₀,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x.B)]
    with N hn he hn₀ hB
  intro m hl hm n hH W stable close y hy
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hp := pow_le_pow_right₀ h1 (show B+2 ≤ e by unfold e; omega)
  have hh : (m:ℝ) ≤ (m:ℝ)^(B+2) := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ B+2 by omega)
  let f := MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)
  let a := fun i => (x.a n i : ℂ)
  let Φ := x.form n
  have read (w : ι → ℂ) : Φ (sample k τ U w) = c * aeval w f := x.read n ℂ τ U w
  have hΦ : ‖Φ‖ ≤ (m:ℝ)^(B+2) := by
    refine (x.bound n).trans ((mul_le_mul (hB.trans (Nat.cast_le.mpr hl)) hH
      ((by norm_num : (0:ℝ) ≤ 2).trans (coeffHeight_min _)) (by positivity)).trans ?_)
    rw [← sq]
    exact pow_le_pow_right₀ h1 (by omega)
  have ha : 1 ≤ ‖aeval a f‖ := by
    unfold a f
    rw [rationalEvalAnchor, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (x.hne n)
  have hne := norm_pos_iff.mp (zero_lt_one.trans_le ha)
  obtain ⟨hg,hanchor⟩ := hN₀ m (hn₀.trans hl)
  obtain ⟨hM,hph,hz,hmain,ht⟩ := hanchor (x.a n) (x.ha n) _ (hh.trans hp) hp Φ hΦ
    (by rw [read, norm_mul c (aeval a f)]; exact le_mul_of_one_le_right (norm_nonneg c) ha)
  obtain ⟨v,hv,hsmall,hprec⟩ := near_space W _ hn hl hm he close
  have hb := hg (x.f n) (x.hf n).2
    (fun t => (coeffHeight_bound _ t).trans (hH.trans hh)) _ (x.hne n) y
    (hy.trans (pow_le_pow_right₀ h1 (by omega)))
  let pts : Bool → ι → ℂ := fun i => if i then y else a
  have growth : ∀ i, ‖translate k τ U b (pts i)‖ ≤ (m:ℝ)^e ∧
      ‖aeval (pts i) f / aeval a f‖ ≤ (m:ℝ)^e := by
    intro i
    cases i
    · exact ⟨ht,by change ‖aeval a f / aeval a f‖ ≤ _; rw [div_self hne,norm_one]; exact hM⟩
    · have ht' := pow_le_pow_right₀ h1 (show s ≤ e by unfold e; omega)
      exact ⟨hb.1.trans ht',hb.2.trans ht'⟩
  by_contra hbad
  refine stableCriterion (0:ℚ) W Φ (fun i => translate k τ U b (pts i))
    (fun i => stable _) (sample k τ U b) v hv (fun _ => 1)
    (fun i => aeval (pts i) f) (fun i => sample k τ U (pts i))
    (fun i => sample_eq_translate k hτ U b (pts i)) false c ((2:ℝ)^(m^4))⁻¹ hne
    (fun i => read (pts i)) (anchor_loss hM (norm_nonneg _) hmain (norm_nonneg _) hph ht hsmall)
    ?_ ?_ rfl
  · intro i
    have hm₀ : 0 < (m:ℝ)^e := zero_lt_one.trans_le hM
    have hma := pos_of_mul_pos_left (zero_lt_one.trans_le hmain) hm₀.le
    have hε : ‖sample k τ U b - v‖ ≤ 1 :=
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hM (n := 3))).trans hsmall.le
    exact (precision_loss hM (norm_nonneg _) hε hma hmain (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (growth i).1 ht hz hph (growth i).2 (by rw [norm_one]; exact hM)).trans hprec
  · intro _ _ h
    obtain ⟨w,hw,hw'⟩ := h true
    apply hbad
    refine (Metric.infDist_le_dist_of_mem (show w ∈ (↑(W ⊓ LinearMap.ker
      (integralForm ℂ (x.c n))) : Set _) from hw)).trans ?_
    rw [dist_eq_norm]
    simp only [corrected, jet_sample_transport]
    simpa only [transformedSample, one_smul, pts, ite_true, Bool.false_eq_true, ite_false, a, f] using hw'

#print axioms QuantitativeInput.corrected_near
end Q484.Quant


