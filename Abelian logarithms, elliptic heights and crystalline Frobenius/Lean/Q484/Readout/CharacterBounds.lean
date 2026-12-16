import Q484.Readout.CharacterJet
import Q484.Arch.ShiftedJet

namespace Q484.Readout
open Q484.PositiveSection Q484.Smooth Q484.Arch Matrix
open scoped Classical

private theorem phaseNorm (a N : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / N)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.div_re, Complex.mul_re, Complex.mul_im]

private theorem stationBound {T : Type} {d : ℕ} (ψ : T → ℂ) (w : T → Fin d → ℂ)
    (t : T) (h : ‖ψ t‖ = 1) (k : Fin d → ℕ) :
    ‖stationJetCoeff ψ w t k‖ ≤ Real.exp (∑ j, ‖w t j‖) := by
  rw [stationJetCoeff, norm_mul, h, one_mul, norm_prod, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [norm_div, norm_pow, Complex.norm_natCast]
  exact Real.pow_div_factorial_le_exp _ (norm_nonneg _) _

private theorem uncompensate {d : ℕ} (w v : Fin d → ℂ) (r : ℝ)
    (hr : 0 < r) (hr' : r ≤ 1) (hv : ∀ j, ‖v j‖ = 1)
    (δ : ℂ) (i : Fin d) {N : ℕ} [NeZero N] (x : Fin N)
    (f ψ : ℂ) (hψ : ‖ψ‖ = 1)
    (he : Complex.exp (-(x.val : ℂ) * δ / N - ((r : ℂ) * v i) * δ) * f =
      ψ * Complex.exp (∑ j, w j * ((r : ℂ) * v j))) :
    ‖f‖ ≤ Real.exp (2 * ‖δ‖ + ∑ j, ‖w j‖) := by
  have hrv (j) : ‖(r : ℂ) * v j‖ ≤ 1 := by
    rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact hr'
  have hx : ‖-(x.val : ℂ) * δ / N‖ ≤ ‖δ‖ := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_natCast]
    apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N) : (0:ℝ) < N)).mpr
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast x.isLt.le) (norm_nonneg _)
  have hc : ‖-(x.val : ℂ) * δ / N - ((r : ℂ) * v i) * δ‖ ≤ 2 * ‖δ‖ := by
    rw [two_mul]
    refine (norm_sub_le _ _).trans (add_le_add hx ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hrv i)
  have hw : ‖∑ j, w j * ((r : ℂ) * v j)‖ ≤ ∑ j, ‖w j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hrv j)
  have h := congrArg (fun z : ℂ =>
    Complex.exp (- (-(x.val : ℂ) * δ / N - ((r : ℂ) * v i) * δ)) * z) he

  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at h
  rw [h, norm_mul, norm_mul, hψ, one_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (add_le_add ((Complex.re_le_norm _).trans
    ((norm_neg _).le.trans hc)) ((Complex.re_le_norm _).trans hw))

set_option maxHeartbeats 1600000 in
theorem characterBounds {V G Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
    {n N d : ℕ} [NeZero N]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ z : Fin n → ℂ, exp (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (u : V)
    (H : Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (m : Option (Fin n) → Fin n → ℤ) (a₀ : ℤ) (δ : ℂ)
    (hp : ∀ j y, H j (periodMatrix period t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
    (hu : H none (t u) = 2 * Real.pi * Complex.I * a₀ + δ)
    (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (S : Finset (Fin d → ℕ)) (idx : Y ≃ FullGrid (Fin n) N × ↥S)
    (p : Equiv.Perm (FullGrid (Fin n) N)) :
    let ψ := fun x : FullGrid (Fin n) N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a₀ m x).val / N)
    let w := fun j => characterDirection H δ i (fun j => e j) (Pi.single j 1)
    let A₀ := Real.exp (2 * ‖δ‖ + ∑ j, ‖w j‖)
    (∀ x : FullGrid (Fin n) N, ∀ v : Fin d → ℂ, (∀ j, ‖v j‖ = 1) →
      ‖∏ j, character period exp (m j) (exp (t.symm (gridLog period t u x j)) +
        exp (t.symm (fun l => (r : ℂ) * v (e j l))))‖ ≤ A₀) ∧
    (∀ y x, ‖shiftedJet S idx p (stationJetCoeff ψ (fun _ => w)) y x‖ ≤ A₀) := by
  intro ψ w A₀
  have hψ (x) : ‖ψ x‖ = 1 := phaseNorm _ _
  constructor
  · intro x v hv
    exact uncompensate w v r hr hr' hv δ i x.1 _ (ψ x) (hψ x)
      ((characterJet period exp ker t u H m a₀ δ hp hu i (fun j => e j) x r v).unique
        (stationSeries ψ (fun _ => w) x r v))
  · intro y x
    rw [shiftedJet, Matrix.of_apply]
    split
    · refine (stationBound ψ (fun _ => w) _ (hψ _) _).trans ?_
      exact Real.exp_le_exp.mpr (le_add_of_nonneg_left (by positivity))
    · rw [norm_zero]
      exact (Real.exp_pos _).le

end Q484.Readout

