import Q484.Scales.Absorption
import Q484.Tensor.Sides

namespace Q484.Scales
open Filter Q484.Tensor
set_option maxHeartbeats 1200000

theorem coordinate_component {ι : Type*} [Fintype ι] (v : ι → ℤ) (j : ι) :
    ((v j).natAbs:ℝ) ≤ ‖v‖ := by
  simpa [Int.norm_eq_abs] using norm_le_pi_norm v j

theorem PaperScale.coordinate_side {m D : ℕ → ℕ} (h : PaperScale m D)
    (k : ℕ) {w : ℕ} (hw : 0 < w) {η : ℝ} (hη : 0 < η) (C c : ℝ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let N := (m i)^k
      ∀ (a : ℝ) (v : Fin w → ℝ) (U : Fin k → ℕ) (B : ℕ) (V : Fin w → ℕ),
        (∀ t, (U t : ℝ) ≤ (m i:ℝ)*(D i:ℝ)^a*R^C) →
        (B:ℝ) ≤ R^c → (∀ j, (V j:ℝ) ≤ v j) →
        ∀ j, R^8 * ((B * ((∏ t, U t) * V j) : ℕ) : ℝ) ≤
          ((N * sideMultiplier v (D i) (a*k) η j : ℕ) : ℝ) := by
  have hp : 0 < η/(2*(w:ℝ)) := by positivity
  filter_upwards [h.absorb k 1 0 (8+c+C*k) hp, h.D_top.eventually (eventually_gt_atTop 0)]
    with i hi hd
  intro R N a v U B V hu hb hv j
  have hD : (0:ℝ) < D i := by exact_mod_cast hd
  have hR : 0 < R := smoothR_pos _
  have hv' := (Nat.cast_nonneg (α := ℝ) (V j)).trans (hv j)
  have hsmall : R^8*R^c*(R^C)^k ≤ (D i:ℝ)^(η/(2*(w:ℝ))) := by
    simp only [Real.rpow_zero, mul_one, one_mul] at hi
    change R^(8+c+C*k) ≤ _ at hi
    rw [Real.rpow_add hR, Real.rpow_add hR, Real.rpow_mul_natCast hR.le] at hi
    rw [show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hi
    exact hi
  have hprod : (∏ t, (U t:ℝ)) ≤ ((m i:ℝ)*(D i:ℝ)^a*R^C)^k := by
    calc
      _ ≤ ∏ _t : Fin k, ((m i:ℝ)*(D i:ℝ)^a*R^C) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun t _ => hu t)
      _ = _ := by simp
  unfold N
  push_cast
  calc
    _ ≤ R^8 * (R^c * (((m i:ℝ)*(D i:ℝ)^a*R^C)^k * v j)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hb (mul_le_mul hprod (hv j) (by positivity) (by positivity))
          (by positivity) (by positivity)) (by positivity)
    _ = (m i:ℝ)^k * (v j * ((D i:ℝ)^(a*k) * (R^8*R^c*(R^C)^k))) := by
      rw [Real.rpow_mul_natCast hD.le, mul_pow, mul_pow]
      ring
    _ ≤ (m i:ℝ)^k * (v j * ((D i:ℝ)^(a*k) * (D i:ℝ)^(η/(2*(w:ℝ))))) := by
      gcongr
    _ ≤ _ := by
      rw [← Real.rpow_add hD]
      exact mul_le_mul_of_nonneg_left (side_scale_le v (D i) (a*k) η j) (by positivity)

end Q484.Scales

