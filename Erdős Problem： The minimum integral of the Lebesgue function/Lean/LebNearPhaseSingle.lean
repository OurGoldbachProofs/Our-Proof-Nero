import LebNearPhaseNum
import LebNearPhaseRaw
import LebNearPhaseRot
import LebNearPhaseLip
import LebNearJ
import LebNearMom
import LebNearPhaseDisc
open MeasureTheory Real Filter
namespace Leb
noncomputable def phaseC (A : ℝ) := 4 * phaseK A ^ 2 + 16 * phaseK A

theorem phase_le {A : ℝ} (ha : 1 ≤ A) : phaseK A ≤ phaseC A := by
  unfold phaseC
  nlinarith [phaseK_ge ha]

theorem phase_single {A : ℝ} {n : ℕ} (ha : 1 ≤ A) (hl : 1 ≤ Real.log n)
    (x : Fin n → ℝ) (nz : ∀ z, ‖z‖ < 1 → F x z ≠ 0)
    (bound : ∀ z, ‖z‖ < 1 → ‖F x z‖ ≤ A * Real.log n / (1-‖z‖)^2 ∧
      ‖(F x z)⁻¹‖ ≤ A * Real.log n / (1-‖z‖)^2)
    (unit : ∀ t s, |s| < 1 → ‖G x t s‖ = 1)
    (hint : ∀ t, IntervalIntegrable (phaseIntegrand (G x) t) volume 0 1)
    (t u : ℝ) : |(J x t).im - (J x u).im| ≤ 16 * phaseC A * Real.log n * |t-u| := by
  have hf : ∀ z, ‖z‖ < 1 → DifferentiableAt ℂ (F x) z := by
    intro z _
    unfold F
    fun_prop
  have hb : 0 ≤ phaseC A := le_trans (by linarith [phaseK_ge ha]) (phase_le ha)
  refine phaseIntegral_lipschitz hl hb (G := rot (F x))
    (fun t s hs => (rot_deriv hf nz t s hs).differentiableAt) ?_ ?_ hint t u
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
#print axioms phase_single
theorem phase : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Interior x →
    integral x ≤ 100 * Real.log n → ∀ s t : ℝ, |(J x s).im - (J x t).im| ≤ B * Real.log n * |s-t| := by
  obtain ⟨A,ha,H⟩ := phase_disc
  refine ⟨16 * phaseC A,by linarith [phaseK_ge ha, phase_le ha],?_⟩
  filter_upwards [H,eventually_ge_atTop (2:ℕ),(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1:ℝ))] with n hn hn2 hl
  intro x hx hi
  have nz : ∀ z, ‖z‖ < 1 → F x z ≠ 0 := fun _ h => F_ne x h
  refine phase_single ha hl x nz (hn x hx hi) (G_unit x) ?_
  intro t
  exact nearJ_integrable x t (fun k => momentCoeff x t (2*k+2))
    (momentCoeff_even hx (by omega) t) (momentCoeff_bound x t)
#print axioms phase
end Leb
