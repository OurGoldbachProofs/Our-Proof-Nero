import Q484.MovingCompare.Sum
import Q484.Upper.ShiftedFull
import Q484.MovingCompare.CostProfile

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Q484.Smooth Q484.Quant Q484.Readout
open Real NumberField Finset
open scoped NumberField Classical

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

structure GridInput {K : Type} [Field K] [NumberField K]
    (τ : K →ₐ[ℚ] ℂ) {s d : ℕ} (base : Entry s d → K) (u : ℕ) (W : ℝ) where
  hd : 0 < d
  count : sqrt (Fintype.card (Entry s d)) ≤ (2 : ℝ)^u
  size : ℝ
  hs : 0 ≤ size
  hsize : sqrt (Fintype.card (Entry s d)) * size + 1 ≤ (2 : ℝ)^W
  allPlaces : ∀ (v : K →+* ℂ) j, ‖v (base j)‖ ≤ size
  approx : arrayNorm ((fun j => τ (base j)) - identityEntry s d) ≤
    1 / (2 : ℝ)^(u^400) * arrayNorm (identityEntry s d)
  bits : ℕ
  G : Ideal (𝓞 K)
  J : Ideal (𝓞 K)
  ne : G ≠ ⊥
  clears : ∀ j, IdealClears G (base j)
  hbits : (bits : ℝ) ≤ W
  hn : normalizedLogNorm J ≤ W * log 2
  hlog : normalizedLogNorm G = 2 * ((bits : ℝ) * log 2) +
    (s : ℝ) * (2 * ((bits : ℝ) * log 2) + normalizedLogNorm J)

theorem GridInput.control {K : Type} [Field K] [NumberField K]
    {τ : K →ₐ[ℚ] ℂ} {s d u : ℕ} {base : Entry s d → K} {W : ℝ}
    (grid : GridInput τ base u W) (hu : 0 < u) :
    (∃ j, base j ≠ 0) ∧
    (∀ v : K →ₐ[ℚ] ℂ, arrayNorm (fun j => v (base j)) + 1 ≤ (2 : ℝ)^W) ∧
    arrayNorm (fun j => τ (base j)) ≤ (2 : ℝ)^((u : ℝ)+1) ∧
    arrayNorm (identityEntry s d) ≤ (2 : ℝ)^((u : ℝ)+1) ∧
    arrayNorm ((fun j => τ (base j)) - identityEntry s d) ≤
      (2 : ℝ)^((u : ℝ) - (u : ℝ)^400) := by
  have h : arrayNorm (identityEntry s d) ≤ (2 : ℝ)^u := by
    have hx := arrayNorm_of_uniform_error (identityEntry s d) 0 1 zero_le_one
      (fun j => by simp only [Pi.zero_apply, sub_zero, identityEntry]; split <;> simp)
    exact le_trans (by simpa using hx) grid.count
  have hh : 1 / (2 : ℝ)^(u^400) ≤ 1 := by
    exact div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  have hv : (2 : ℝ)^((u : ℝ)+1) = 2 * (2 : ℝ)^u := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast, mul_comm]
  refine ⟨grid_relative_nonzero hu grid.hd τ.toRingHom _ grid.approx,?_,?_,?_,?_⟩
  · intro v
    apply le_trans _ grid.hsize
    apply add_le_add_left
    simpa using arrayNorm_of_uniform_error (fun j => v (base j)) 0 grid.size grid.hs
      (fun j => by simpa using grid.allPlaces v.toRingHom j)
  · rw [hv]
    apply (grid_identity_size _ grid.approx).trans
    exact mul_le_mul (by linarith only [hh]) h (arrayNorm_nonneg _) (by norm_num)
  · rw [hv]
    exact h.trans (by linarith [show 0 ≤ (2 : ℝ)^u by positivity])
  · apply grid.approx.trans
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
      ← Nat.cast_pow, Real.rpow_natCast, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right h (by positivity)

end Q484.MovingCompare
