import Q484.Readout.ShiftPhysical
import Q484.Smooth.GlobalShiftMagnitude
import Q484.Scales.Paper

namespace Q484.PositiveSection
open Q484.Readout Q484.Smooth Q484.Arch Q484.Scales Filter Matrix
open scoped Fin.CommRing

set_option maxHeartbeats 1200000 in
theorem letterIdealSize {n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m N : ℕ} [NeZero N] (b : Fin d → ℤ),
      (∀ i, (b i).natAbs ≤ m) → ∀ {Y : Type} (S : Finset (Fin d → ℕ))
      (idx : Y ≃ FullGrid (Fin n) N × ↥S) (p : Equiv.Perm (FullGrid (Fin n) N))
      (u : FullGrid (Fin n) N → FullGrid (Fin n) N) (i j : Y),
      ‖shiftedJet S idx p (fun x => physicalJet h period t mark b (u x)) i j‖ ≤
        Real.exp (C * m) := by
  let M := shiftBasisMatrix h period t mark
  let D := ∑ i, ∑ j, ‖M i j‖
  have hD : 0 ≤ D := by unfold D; positivity
  have hm (i j) : ‖M i j‖ ≤ D := by
    have hi : ‖M i j‖ ≤ ∑ k, ‖M i k‖ :=
      Finset.single_le_sum (f := fun k => ‖M i k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    exact hi.trans (Finset.single_le_sum (f := fun k => ∑ l, ‖M k l‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  refine ⟨(d : ℝ) * (d * D), by positivity, ?_⟩
  intro m N _ b hb Y S idx p u i j
  have hb' (k) : ‖(b k : ℂ)‖ ≤ (m : ℝ) := by
    simpa only [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      using (Nat.cast_le.mpr (hb k) : ((b k).natAbs : ℝ) ≤ (m : ℝ))
  have hw := globalShiftMatrixMagnitude M b (Nat.cast_nonneg m) hb' hm
  unfold M shiftBasisMatrix at hw
  rw [shiftDirection_mulVec, show (d : ℝ) * (d * (m * D)) = d * (d * D) * m by ring] at hw
  unfold shiftedJet
  rw [Matrix.of_apply]
  split
  · refine le_trans ?_ (Real.exp_le_exp.mpr hw)
    have hp (a : ℕ) : ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / N)‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
    simp only [physicalJet, stationJetCoeff]
    rw [norm_mul, hp, one_mul, norm_prod, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact Real.pow_div_factorial_le_exp _ (norm_nonneg _) _
  · rw [norm_zero]
    exact (Real.exp_pos _).le

theorem letterIdealSizeScale {C : ℝ} (hC : 0 ≤ C) {a : ℕ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ Real.exp (C * m) ∧
      Real.exp (C * m) + 1 ≤ (2 : ℝ)^((m : ℝ) * smoothR m ^ a) := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 1, smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop ((Real.log 2 + C) / Real.log 2))]
    with m hm hr hc
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : 1 ≤ Real.exp (C * m) := Real.one_le_exp (by positivity)
  refine ⟨h₁, (add_le_add le_rfl h₁).trans ?_⟩
  rw [← two_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hx : Real.log 2 + C ≤ smoothR m ^ a * Real.log 2 :=
    (div_le_iff₀ ht).mp (hc.trans (by simpa using pow_le_pow_right₀ hr (show 1 ≤ a from ha)))
  calc
    _ = Real.exp (Real.log 2 + C * m) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg m),
        mul_le_mul_of_nonneg_left hm' ht.le])

end Q484.PositiveSection
