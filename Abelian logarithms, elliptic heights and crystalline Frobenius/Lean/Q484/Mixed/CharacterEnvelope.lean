import Q484.Mixed.CharacterFinite
import Q484.Mixed.CharacterArch
import Q484.AddChange.IntegerCost
import Q484.Local.CoefficientHeight

namespace Q484.Mixed
open NumberField Q484.Local Q484.AddChange

/-- All bounded characters and all layers on the same grid use one denominator. -/
theorem characterEnvelope {F : Type} [Field F] [NumberField F]
    (I T : Type) [Fintype I] [Fintype T] (J N : ℕ) (hN : 0 < N) (A : ℝ) :
    jointEnvelope (K := F) (fun z => ∃ j h : ℕ, j ≤ N ∧ h ≤ J ∧
      ∃ (ζ : T → Fˣ) (a : T → ℤ), (∀ i, (ζ i : F) ^ N = 1) ∧
        (∑ i, |(a i : ℝ)|) ≤ A ∧ ∃ d, (characterLayer I j N ζ a h).coeff d = z)
      (Real.log ((N ^ J * J.factorial : ℕ) : ℝ) + J * Real.log (max 1 A)) := by
  let M := N ^ J * J.factorial
  have hM : 0 < M := Nat.mul_pos (pow_pos hN J) (Nat.factorial_pos J)
  have hA : 1 ≤ max (1 : ℝ) A := le_max_left _ _
  refine ⟨fun v => Real.log ((v (M : F))⁻¹), fun _ => J * Real.log (max 1 A),
    integerLog_nonneg M, fun _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hA),
    ?_, ?_, ?_⟩
  · rintro v _ ⟨j,h,_,hh,ζ,a,hζ,_,d,rfl⟩
    have hv : 0 < v (M : F) := v.val.pos (Nat.cast_ne_zero.mpr hM.ne')
    rw [Real.exp_log (inv_pos.mpr hv)]
    refine (characterLayer_finite j hN.ne' ζ hζ a h d v).trans ?_
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le hv
    have hd : N ^ h * h.factorial ∣ M :=
      mul_dvd_mul (pow_dvd_pow N hh) (Nat.factorial_dvd_factorial hh)
    obtain ⟨k,hk⟩ := hd
    rw [hk, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, map_mul]
    have hk1 : v (k : F) ≤ 1 :=
      (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
        (by simp) (map_one v)
    exact mul_le_of_le_one_right (NonnegHomClass.apply_nonneg v _) hk1
  · rintro v _ ⟨j,h,hj,hh,ζ,a,hζ,ha,d,rfl⟩
    refine (characterLayer_arch v.embedding hN hj ζ hζ a h d).trans ?_
    rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hA)]
    exact (pow_le_pow_left₀ (by positivity) (ha.trans (le_max_right _ _)) h).trans
      (pow_le_pow_right₀ hA hh)
  · intro s
    rw [coefficientCost, ← Finset.sum_mul, infinite_weight_normalized, one_mul]
    exact add_le_add (integerCost_le M hM s) le_rfl

end Q484.Mixed

