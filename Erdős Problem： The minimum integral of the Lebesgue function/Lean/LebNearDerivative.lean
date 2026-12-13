import LebNearPhaseSingle
open MeasureTheory Real Filter Set Topology
noncomputable section
namespace Leb

set_option maxHeartbeats 1000000 in
private theorem phase_diff_under_integral {n : ℕ} (hn : 1 ≤ Real.log n) {C : ℝ} (hc : 0 ≤ C)
    {f : ℝ → ℝ → ℂ} (hf : ∀ t, IntervalIntegrable (f t) volume 0 1)
    (h : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t, ∃ d : ℂ,
      HasDerivAt (fun v => f v s) d t ∧ ‖d‖ ≤ C * phaseMajorant n s)
    (t : ℝ) :
    ∃ d : ℂ, HasDerivAt (fun u => (1/2 : ℂ) * ∫ s in (0:ℝ)..1, f u s) d t ∧
      ‖d‖ ≤ C * Real.log n := by
  let f' := fun u s : ℝ => deriv (fun v => f v s) u
  have bound : ∀ s ∈ Ioo (0:ℝ) 1, ∀ u,
      HasDerivAt (fun v => f v s) (f' u s) u ∧ ‖f' u s‖ ≤ C * phaseMajorant n s := by
    intro s hs u
    obtain ⟨d,hd,b⟩ := h s hs u
    unfold f'
    rw [hd.deriv]
    exact ⟨hd,b⟩
  have m : AEStronglyMeasurable (f' t) (volume.restrict (Ioc (0:ℝ) 1)) := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ))
      (f := fun u => u⁻¹ • (f (t+u) - f t))
      (fun u => ((hf (t+u)).aestronglyMeasurable.sub (hf t).aestronglyMeasurable).const_smul u⁻¹)
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards with s hs
    change Tendsto (fun u : ℝ => u⁻¹ • (f (t+u) s - f t s)) (𝓝[≠] 0) (𝓝 (f' t s))
    exact (hasDerivAt_iff_tendsto_slope_zero (f := fun v => f v s) (x := t)).mp (bound s hs t).1
  have hbound : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc (0:ℝ) 1 → ∀ u,
      HasDerivAt (fun v => f v s) (f' u s) u ∧ ‖f' u s‖ ≤ C * phaseMajorant n s := by
    rw [← ae_restrict_iff' measurableSet_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall bound)
  have bi := (phaseMajorant_integrable n).const_mul C
  have result := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := f') (x₀ := t) (s := Set.univ) univ_mem
    (by rw [uIoc_of_le zero_le_one]; exact Eventually.of_forall fun u => (hf u).aestronglyMeasurable)
    (hf t) (by rw [uIoc_of_le zero_le_one]; exact m)
    (by rw [uIoc_of_le zero_le_one]; exact hbound.mono fun s hs mem u _ => (hs mem u).2)
    bi
    (by rw [uIoc_of_le zero_le_one]; exact hbound.mono fun s hs mem u _ => (hs mem u).1)
  refine ⟨_,result.2.const_mul (1/2:ℂ),?_⟩
  have r := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (f := f' t) (hbound.mono fun s hs mem => (hs mem t).2) bi
  rw [intervalIntegral.integral_const_mul, phaseMajorant_integral] at r
  rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left hn hc]
theorem phase_derivative_single {A : ℝ} {n : ℕ} (ha : 1 ≤ A) (hl : 1 ≤ Real.log n)
    (x : Fin n → ℝ) (nz : ∀ z, ‖z‖ < 1 → F x z ≠ 0)
    (bound : ∀ z, ‖z‖ < 1 → ‖F x z‖ ≤ A * Real.log n / (1-‖z‖)^2 ∧
      ‖(F x z)⁻¹‖ ≤ A * Real.log n / (1-‖z‖)^2)
    (unit : ∀ t s, |s| < 1 → ‖G x t s‖ = 1)
    (hint : ∀ t, IntervalIntegrable (phaseIntegrand (G x) t) volume 0 1)
    (t : ℝ) : ∃ d : ℂ, HasDerivAt (J x) d t ∧ ‖d‖ ≤ 8 * phaseC A * Real.log n := by
  have hf : ∀ z, ‖z‖ < 1 → DifferentiableAt ℂ (F x) z := by
    intro z _
    unfold F
    fun_prop
  have hb : 0 ≤ phaseC A := le_trans (by linarith [phaseK_ge ha]) (phase_le ha)
  refine phase_diff_under_integral hl (show 0 ≤ 8 * phaseC A by positivity) hint ?_ t
  refine phaseIntegrand_bound hl hb (G := rot (F x))
    (fun t s hs => (rot_deriv hf nz t s hs).differentiableAt) ?_ ?_
  · intro v s hp hs
    have est : ∀ z : ℂ, ‖z‖ < 3/4 →
        ‖logDeriv (F x) z‖ ≤ phaseK A * Real.sqrt (Real.log n) := fun z hz =>
      (phase_raw ha hl hf nz bound (z := z) (by linarith)).trans (phase_num_small ha hl hz)
    have diff := phase_diff hf nz
    have H := rot_small hf nz unit (fun z hz => est z (by linarith))
      (fun _ hz => symmetric_sub_bound diff (fun z hz => est z (mem_ball_zero_iff.mp hz)) hz)
      v s (by rwa [abs_of_pos hp])
    refine H.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    unfold phaseC
    rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ Real.log n)]
    have r : Real.sqrt (Real.log n) ≤ Real.log n :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    nlinarith [mul_le_mul_of_nonneg_left r (show 0 ≤ phaseK A by linarith [phaseK_ge ha])]
  · intro v s hp hs
    apply rot_large hf nz unit v s hs
    intro z hz
    have H := phase_raw ha hl hf nz bound (z := z) (by rwa [hz])
    rw [hz] at H
    have h : |s| ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith,hs⟩
    exact H.trans ((phase_num_large ha hl h).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (phase_le ha) (phaseMajorant_nonneg hl h)) (by linarith)))
#print axioms phase_derivative_single
theorem phase_derivative : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Interior x →
    integral x ≤ 100 * Real.log n → ∀ t : ℝ, ∃ d : ℂ, HasDerivAt (J x) d t ∧ ‖d‖ ≤ B * Real.log n := by
  obtain ⟨A,ha,H⟩ := phase_disc
  refine ⟨8 * phaseC A,by linarith [phaseK_ge ha, phase_le ha],?_⟩
  filter_upwards [H,eventually_ge_atTop (2:ℕ),(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1:ℝ))] with n hn hn2 hl
  intro x hx hi
  have nz : ∀ z, ‖z‖ < 1 → F x z ≠ 0 := fun _ h => F_ne x h
  refine phase_derivative_single ha hl x nz (hn x hx hi) (G_unit x) ?_
  · intro t
    exact nearJ_integrable x t (fun k => momentCoeff x t (2*k+2))
      (momentCoeff_even hx (by omega) t) (momentCoeff_bound x t)
#print axioms phase_derivative
end Leb


