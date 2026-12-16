import Q484.TraceNext.RealLoss
import Q484.Scales.CriterionBudget

namespace Q484.TraceNext
open Q484.Scales Q484.TraceFull Filter Asymptotics
set_option maxHeartbeats 1600000

/-- Uniform cutoff for the scalar size conditions in directedInstall.
The eventual level may depend on z but the cutoff 41 does not. -/
theorem paperSize {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C z : ℝ) (hz : 41 ≤ z) :
    ∀ᶠ i in atTop,
      let m := M i
      let R := smoothR m
      let R₀ := 2*R
      let N := m^k
      let J₀ := jetOrder m
      let J := ⌈(m:ℝ)*R^20⌉₊
      ((N:ℝ)*J₀)^k ≤ (2:ℝ)^(R₀^z) ∧
      (J:ℝ) ≤ m*R₀^z ∧
      (m:ℝ)*R₀^z ≤ ((m^3:ℕ):ℝ) ∧
      12 ≤ R₀^z ∧ 12 ≤ R₀ ∧
      ∀ B : ℕ, (B:ℝ) ≤ (m:ℝ)*D i^(2*a)*R^C →
        ((B^k:ℕ):ℝ) ≤ 2^(R₀^z) := by
  have h := floor_scale hm hd hr hl
  filter_upwards [hm.eventually (eventually_ge_atTop 2),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 12),
    h.jet_order, h.precision_square 0 (2*z),
    realLossSquare hm hd hr hl ha C,
    hm.eventually (grid_size hk ((k+3)*k)), hm.eventually (grid_size hk (2*k)),
    (h.U_R k 1 one_pos).bound one_pos] with i hm2 hR hjet hs hB hp hb hu
  intro m R R₀ N J₀ J
  have hm' : 2 ≤ (m:ℝ) := by unfold m; exact_mod_cast hm2
  have hm1 : 1 ≤ (m:ℝ) := by linarith
  have hr' : 12 ≤ R := hR
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have hr2 : 12 ≤ R₀ := by unfold R₀; linarith
  have hz0 : 0 ≤ z := by linarith
  have hlow : R₀ ≤ R₀^z := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ R₀ by linarith) (show 1 ≤ z by linarith)
  have hhigh : R₀^z ≤ (m:ℝ) := by
    have hpow := Real.rpow_le_rpow (show 0 ≤ R₀ by linarith)
      (show R₀ ≤ R^(2:ℝ) by rw [Real.rpow_two]; unfold R₀; nlinarith) hz0
    rw [← Real.rpow_mul hr0.le] at hpow
    refine hpow.trans ?_
    simp only [precision, mul_zero, Real.rpow_zero, mul_one, sq] at hs
    exact le_of_mul_le_mul_left hs (by linarith : 0 < (m:ℝ))
  have hj₀ : (J₀ : ℝ) ≤ (m:ℝ)*R₀^z := by
    have ht : R^41 ≤ R₀^z := by
      have hh := Real.rpow_le_rpow_of_exponent_le hr1
        (show ((41:ℕ):ℝ) ≤ z by simpa using hz)
      rw [Real.rpow_natCast] at hh
      exact hh.trans (Real.rpow_le_rpow hr0.le (by unfold R₀; linarith) hz0)
    refine hjet.2.trans ?_
    calc
      _ = (m:ℝ) * (2 * R^40) := by change 2*(m:ℝ)*R^40 = _; ring
      _ ≤ (m:ℝ) * R^41 := by
        rw [pow_succ R 40, mul_comm (R^40)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
  have hpoly : (m:ℝ)*R₀^z ≤ ((m^3:ℕ):ℝ) := by
    rw [Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left hhigh (Nat.cast_nonneg _)).trans
      (by rw [← sq]; exact pow_le_pow_right₀ hm1 (by decide))
  have hu' : (auxU k m:ℝ) ≤ R := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_pos (smoothR_pos _), one_mul] using hu
  have hcap : ((2^auxU k m:ℕ):ℝ) ≤ (2:ℝ)^(R₀^z) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (hu'.trans ((show R ≤ R₀ by unfold R₀; linarith).trans hlow))
  refine ⟨?_, ?_, hpoly, hr2.trans hlow, hr2, ?_⟩
  · have hj₁ : J₀ ≤ m^3 := Nat.cast_le.mp (hj₀.trans hpoly)
    have hu₁ : (N*J₀)^k ≤ 2^auxU k m := by
      refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left N hj₁) k).trans ?_
      unfold N
      rw [← pow_add, ← pow_mul]
      exact hp
    rw [← Nat.cast_mul, ← Nat.cast_pow]
    exact (Nat.cast_le.mpr hu₁).trans hcap
  · have hj : J ≤ J₀ := Nat.ceil_mono (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr1 (by decide : 20 ≤ 40)) (Nat.cast_nonneg m))
    exact (Nat.cast_le.mpr hj).trans hj₀
  · intro B hbound
    have hb' : B ≤ m^2 := by exact_mod_cast hbound.trans hB
    have ht : B^k ≤ 2^auxU k m :=
      (Nat.pow_le_pow_left hb' k).trans (by rw [← pow_mul]; exact hb)
    exact (Nat.cast_le.mpr ht).trans hcap

end Q484.TraceNext
