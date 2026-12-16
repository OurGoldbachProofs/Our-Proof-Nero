import Q484.Spectral.LatticeNetwork
import Q484.Spectral.Dyadic

namespace Q484.Spectral
open scoped Classical
attribute [local instance] LatticePorts.positive

variable {r R : ℕ} {g : Fin r → ℝ} {J L : Type} [Fintype J] [Fintype L]
    (D : J → LatticePorts r R g)
    (sign : latticeInputs D → latticeWords D → latticeLegs D → L → Bool)

theorem latticeRaw_unit_coordinate (y : latticeInputs D) :
    ∃ x, ‖latticeRawContraction D sign y x‖ = 1 := by
  obtain ⟨w,hw,_⟩ := latticeWords_unique D y
  refine ⟨latticeOutput D y w, ?_⟩
  rw [latticeRawContraction_eq, latticeContraction_eq,
    sweepCoefficient_norm _ _ _ (latticeWords_unique D) y w hw, ite_eq_left rfl]

private theorem dyadic_unit_obstruction {a z : ℝ} (ha : 0 < a) (p : ℤ)
    (hz : |z| ≤ (2 : ℝ) ^ (-a)) :
    |(2 : ℝ) ^ ⌈a⌉₊ * (p : ℝ) + z| ≠ 1 := by
  have hq : 0 < ⌈a⌉₊ := Nat.ceil_pos.mpr ha
  have ht : |z| < 1 := hz.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (neg_neg_of_pos ha))
  intro eq
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp eq with h | h
  · have e : z = 1 - 2 ^ ⌈a⌉₊ * (p : ℝ) := by linarith
    rw [e] at ht
    exact (dyadic_gap _ hq p).not_gt ht
  · have e : -z = 1 - 2 ^ ⌈a⌉₊ * ((-p : ℤ) : ℝ) := by push_cast; linarith
    rw [← abs_neg z, e] at ht
    exact (dyadic_gap _ hq (-p)).not_gt ht

/-- Apply to the pattern sum returned by latticeNetwork, in row-column order.
Every input column has a nonzero approximant entry. -/
theorem latticeApproximant_column (Z : latticeOutputs D → latticeInputs D → ℝ)
    (a : ℝ) (ha : 0 < a) (m : ℕ)
    (h : ∀ x y, ∃ p z : ℤ, latticeRawContraction D sign y x =
      ((Z x y + 2 ^ ⌈a⌉₊ * (p : ℝ) + (z : ℝ) / 2 ^ m : ℝ) : ℂ) ∧
      |(z : ℝ) / 2 ^ m| ≤ (2 : ℝ) ^ (-a))
    (y : latticeInputs D) : ∃ x, Z x y ≠ 0 := by
  obtain ⟨x,hx⟩ := latticeRaw_unit_coordinate D sign y
  obtain ⟨p,z,he,hz⟩ := h x y
  refine ⟨x, fun hzero => ?_⟩
  rw [he, hzero, zero_add, Complex.norm_real, Real.norm_eq_abs] at hx
  exact dyadic_unit_obstruction ha p hz hx

theorem latticeApproximant (Z : latticeOutputs D → latticeInputs D → ℝ)
    (a : ℝ) (ha : 0 < a) (m : ℕ)
    (h : ∀ x y, ∃ p z : ℤ, latticeRawContraction D sign y x =
      ((Z x y + 2 ^ ⌈a⌉₊ * (p : ℝ) + (z : ℝ) / 2 ^ m : ℝ) : ℂ) ∧
      |(z : ℝ) / 2 ^ m| ≤ (2 : ℝ) ^ (-a)) : Z ≠ 0 := by
  obtain ⟨x,hx⟩ := latticeApproximant_column D sign Z a ha m h (fun _ _ _ _ => 0)
  intro hzero
  rw [hzero] at hx
  exact hx rfl

end Q484.Spectral
