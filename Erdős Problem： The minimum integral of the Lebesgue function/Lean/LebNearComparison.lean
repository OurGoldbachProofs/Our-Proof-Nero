import LebNearIneq
import LebNearFourier
import LebChebSingFourier
import LebNearJ
import LebNearMom
import LebReflect
import LebZeros
open Real MeasureTheory Filter
open scoped Real BigOperators
noncomputable section
namespace Leb

theorem signed_identity {n : ℕ} {x : Fin n → ℝ} (hn : 0 < n) (hx : Interior x) (t : ℝ) :
    (∑ j, (w (phi x j + t/2) - a t) * quotient x j t) =
       2*(2/π - a t)*sin (n*t) -
       4/π * (sin (n*t) * (J x t).re + cos (n*t) * (J x t).im) :=
  near_fourier x t coeff_sum sin_abs_series (sumQuotient hx hn t)
    (nearJ_series x t (fun k => momentCoeff x t (2*k+2))
      (momentCoeff_even hx hn t) (momentCoeff_bound x t))

theorem near_of_phase
    (phase : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Interior x →
      integral x ≤ 100 * Real.log n →
      ∀ s t : ℝ, |(J x s).im - (J x t).im| ≤ B * Real.log n * |s-t|) :
    ∀ᶠ M : ℝ in atTop, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Interior x →
      integral x ≤ 100 * Real.log n →
      near (delta M n) (zeros n) - C * rate n ≤ near (delta M n) x := by
  obtain ⟨B,hB,H⟩ := phase
  obtain ⟨C₁,hC₁⟩ := oscillatory_error B hB
  filter_upwards [weight_error, eventually_gt_atTop (0:ℝ)] with M hM pos
  obtain ⟨C₂,hC₂⟩ := hM
  refine ⟨1/π*C₁+1/4*C₂, ?_⟩
  filter_upwards [H,hC₁,hC₂,eventually_ge_atTop (2:ℕ)] with n hphase ho he hn
  intro x hx small
  have hlog := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  have hd : 0 < delta M n := by unfold delta h; positivity
  have lip := hphase x hx small
  have zero : (J x 0).im = 0 := by rw [J_zero]; rfl
  have bd := near_integral_bound x hn hd (mul_pos hB hlog).le zero lip
    (J_nonpos x) (signed_identity (by omega) hx)
    (near_integrable hn (zeros_interior n) hd) (near_integrable hn hx hd)
  have e := ho (delta M n) hd (fun t => (J x t).im) zero lip
  have e₁ := mul_le_mul_of_nonneg_left e (show 0 ≤ 1/π by positivity)
  have e₂ := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 1/4 by norm_num)
  rw [add_mul, mul_assoc, mul_assoc]
  linarith only [bd,e₁,e₂]

#print axioms signed_identity
#print axioms near_of_phase
end Leb
