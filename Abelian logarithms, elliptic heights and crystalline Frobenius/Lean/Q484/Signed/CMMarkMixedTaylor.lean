import Q484.Signed.CMMarkTaylorCoefficients

namespace Q484.Signed
open NumberField
variable {F : Type*} [Field F] [NumberField F]

noncomputable def cmMarkMixedTaylor (U : ℕ → ℕ → F) (w : F) (k i j : ℕ) : F :=
  U (i+k) j * w^i / ((i.factorial : F) * k.factorial * j.factorial)

theorem cm_mark_mixed_taylor_integral {base N : ℕ}
    (U : ℕ → ℕ → F) (w : F) (k i j : ℕ)
    (hU : ∀ m n, ∃ z : 𝓞 F, ((base^(m+n) : ℕ) : F) * U m n = algebraMap (𝓞 F) F z)
    (hw : ∃ z : 𝓞 F, (N : F) * w = algebraMap (𝓞 F) F z) :
    ∃ z : 𝓞 F, ((base^(i+j+k) * N^(i+j) * (i+j).factorial * k.factorial : ℕ) : F) *
      cmMarkMixedTaylor U w k i j = algebraMap (𝓞 F) F z := by
  obtain ⟨a, ha⟩ := cm_mark_taylor_integral (c := j) (fun m => U m j) w k i
    (fun m => hU m j) hw
  obtain ⟨r, hr⟩ := Nat.factorial_mul_factorial_dvd_factorial_add i j
  refine ⟨a * (N : 𝓞 F)^j * r, ?_⟩
  rw [map_mul, map_mul, map_pow, map_natCast, map_natCast, ← ha, hr,
    show i+j+k = i+(k+j) by omega, cmMarkMixedTaylor, cmMarkTaylorCoeff]
  have fi : (i.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have fj : (j.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have fk : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  simp only [Nat.cast_mul, Nat.cast_pow, pow_add]
  field_simp
  <;> ring

variable (p : ℕ) [Fact p.Prime] {L : Type*} [NormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L]

theorem cm_mark_mixed_taylor_norm (σ : F →+* L) (U : ℕ → ℕ → F) (w : F) (k i j : ℕ)
    {A R S : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hU : ∀ m n, ‖σ (U m n)‖ ≤ A^(m+n))
    (hw : ‖σ w‖ * A * (p : ℝ) * R ≤ 1) (hs : A * (p : ℝ) * S ≤ 1) :
    ‖σ (cmMarkMixedTaylor U w k i j)‖ * R^i * S^j ≤ (A * (p : ℝ))^k := by
  have hi := cm_mark_taylor_norm p σ (fun m => U m j) w k i (pow_nonneg hA j) hA hR
    (fun m => by simpa only [pow_add, mul_comm (A^m)] using hU m j) hw
  have hj : ‖(j.factorial : L)⁻¹‖ ≤ (p : ℝ)^j := by
    simpa [cmMarkTaylorCoeff] using cm_mark_taylor_norm p σ (fun _ => (1 : F)) 0 j 0
      (A := 1) (B := 1) (R := 0) zero_le_one zero_le_one le_rfl
      (fun _ => by simp) (by simp)
  have eq : cmMarkMixedTaylor U w k i j =
      cmMarkTaylorCoeff (fun m => U m j) w k i * (j.factorial : F)⁻¹ := by
    simp only [cmMarkMixedTaylor, cmMarkTaylorCoeff, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [eq, map_mul, map_inv₀, map_natCast, norm_mul, mul_right_comm _ _ (R^i)]
  calc
    _ ≤ A^j * (A * (p : ℝ))^k * (p : ℝ)^j * S^j := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hi hj (norm_nonneg _) (by positivity))
        (pow_nonneg hS _)
    _ = (A * (p : ℝ))^k * (A * (p : ℝ) * S)^j := by simp only [mul_pow]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hs)

end Q484.Signed
