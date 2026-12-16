import Q484.Readout.DiscCover
import Q484.Readout.ShiftPower
import Q484.Readout.ShiftScaling
import Q484.Readout.NormInclusion
import Q484.Readout.DyadicNorm
import Q484.Readout.PowerBudget

namespace Q484.Readout
open NumberField FractionalIdeal
open scoped NumberField Pointwise

variable {F J K : Type} [Field F] [NumberField F]

theorem shiftFraction_ne [Fintype J] (q : ℕ) (T : J → F) (ht : ∃ j, T j ≠ 0) :
    shiftFraction q T ht ≠ 0 := by
  intro he
  apply shiftIdeal_ne_bot q T
  ext z
  change z ∈ shiftFraction q T ht ↔ z ∈ (⊥ : Submodule (𝓞 F) F)
  rw [he]
  simp

theorem power_shift_norm [Fintype J] (q t : ℕ) (T : J → F)
    (A : K → F) (x : K → Fin t → J) (hx : ∀ k, A k = ∏ i, T (x k i))
    (ht : ∃ j, T j ≠ 0) (ha : ∃ k, A k ≠ 0) :
    absNorm (shiftFraction q A ha) ≤
      (2 : ℚ) ^ (q * Module.finrank ℚ F) * absNorm (shiftFraction 0 T ht) ^ t := by
  have hi : (shiftIdeal 0 T) ^ t ≤ shiftIdeal 0 A := by
    intro z hz
    rw [mem_shiftIdeal]
    intro k
    rw [hx]
    exact (mem_shiftIdeal 0 _ z).mp (shiftIdeal_pow_le T t hz) (x k)
  rw [← dyadic_absNorm F q, ← map_pow, ← map_mul]
  apply fractional_absNorm_antitone
  · apply mul_ne_zero _ (pow_ne_zero _ (shiftFraction_ne 0 T ht))
    intro he
    have hh := dyadic_absNorm F q
    rw [he, map_zero] at hh
    exact (by positivity : (2 : ℚ) ^ (q * Module.finrank ℚ F) ≠ 0) hh.symm
  · change ((spanSingleton (nonZeroDivisors (𝓞 F)) ((2 : F)^q) * (shiftFraction 0 T ht)^t : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : Submodule (𝓞 F) F) ≤ shiftIdeal q A
    rw [dyadic_mul_submodule, shiftIdeal_scaling q A, coeToSubmodule_pow]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨y, hi hy, rfl⟩

theorem power_discCost [Fintype J] [Fintype K] (q t : ℕ) (T : J → F)
    (A : K → F) (x : K → Fin t → J) (hx : ∀ k, A k = ∏ i, T (x k i))
    (ht : ∃ j, T j ≠ 0) (ha : ∃ k, A k ≠ 0) :
    discCost (shiftFraction q A ha) ≤
      Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * (Real.logb 2 (absNorm (shiftFraction 0 T ht) : ℝ) /
        (Module.finrank ℚ F : ℝ)) := by
  apply power_log_budget q t _ Module.finrank_pos
  · exact_mod_cast (absNorm_nonneg _).lt_of_ne (Ne.symm (mt absNorm_eq_zero_iff.mp
      (shiftFraction_ne 0 T ht)))
  · exact_mod_cast (absNorm_nonneg _).lt_of_ne (Ne.symm (mt absNorm_eq_zero_iff.mp
      (shiftFraction_ne q A ha)))
  · exact_mod_cast power_shift_norm q t T A x hx ht ha

end Q484.Readout


