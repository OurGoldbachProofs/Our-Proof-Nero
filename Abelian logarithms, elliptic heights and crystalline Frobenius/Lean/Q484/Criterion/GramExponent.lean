import Q484.Criterion.BoundedJetRegisters

namespace Q484.Criterion
set_option maxHeartbeats 1200000

theorem gramExponent {w d bits : ℕ} (hw : w ≤ d)
    {x ε M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    (w : ℝ) * ((w.factorial * (((d * (2^bits * 2^bits) : ℕ) : ℝ) + 1)^w) *
      (d * (((2^bits : ℕ) : ℝ) * (x + ε)))) ≤
    (2:ℝ)^((2*d*d + 2*d + 1)*(bits+1)) * (M+1) := by
  have hd : (d : ℝ) + 1 ≤ 2^d := by
    exact_mod_cast (show d + 1 ≤ 2^d from Nat.lt_two_pow_self)
  have hd' : (d : ℝ) ≤ 2^d := by linarith
  have hw' : (w : ℝ) ≤ 2^d := (Nat.cast_le.mpr hw).trans hd'
  have hf : (w.factorial : ℝ) ≤ (2:ℝ)^(d*d) := by
    rw [pow_mul]
    exact (show (w.factorial : ℝ) ≤ (w:ℝ)^w by exact_mod_cast Nat.factorial_le_pow w).trans
      ((pow_le_pow_left₀ (by positivity) hw' w).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hw))
  have ht : (1:ℝ) ≤ 2^bits * 2^bits :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have hb : ((d * (2^bits * 2^bits) : ℕ) : ℝ) + 1 ≤ (2:ℝ)^(d + (bits + bits)) := by
    push_cast
    rw [pow_add, pow_add]
    exact (add_le_add le_rfl ht).trans (by
      simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hd
        (show 0 ≤ (2:ℝ)^bits * 2^bits by positivity))
  have hp : (((d * (2^bits * 2^bits) : ℕ) : ℝ) + 1)^w ≤
      (2:ℝ)^((d + (bits + bits))*d) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hb w).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hw)
  have hm := hx.trans hxM
  calc
    _ ≤ (2:ℝ)^d * ((2^(d*d) * 2^((d + (bits + bits))*d)) *
        (2^d * (2^bits * (M + 1)))) := by
      have hcast : ((2^bits : ℕ) : ℝ) = (2:ℝ)^bits := by norm_cast
      rw [hcast]
      exact mul_le_mul hw' (mul_le_mul (mul_le_mul hf hp (by positivity) (by positivity))
        (mul_le_mul hd' (mul_le_mul_of_nonneg_left (add_le_add hxM hε₁) (by positivity))
          (by positivity) (by positivity)) (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = (2:ℝ)^(d + (d*d + (d + (bits + bits))*d + (d + bits))) * (M+1) := by
      simp only [pow_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith [Nat.zero_le (2*d*d*bits)]

theorem gramCoordinatesExponent {I : Type} [Fintype I] [DecidableEq I] {w bits : ℕ}
    (hw : w ≤ Fintype.card I) (z : Fin w → ℂ) (x : I → ℂ) {ε M : ℝ}
    (hx : ‖x‖ ≤ M) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hz : ∀ j, ‖z j‖ ≤ w * ((w.factorial *
        (((Fintype.card I * (2^bits * 2^bits) : ℕ) : ℝ) + 1)^w) *
        (Fintype.card I * (((2^bits : ℕ) : ℝ) * (‖x‖ + ε))))) :
    ∀ j, ‖z j‖ ≤ (2:ℝ)^((2*Fintype.card I*Fintype.card I +
      2*Fintype.card I + 1)*(bits+1)) * (M+1) :=
  fun j => (hz j).trans (gramExponent (bits := bits) hw (norm_nonneg _) hx hε hε₁)

end Q484.Criterion
