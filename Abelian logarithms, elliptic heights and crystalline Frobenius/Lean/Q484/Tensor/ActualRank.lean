import Q484.Smooth.WaveTransfer

namespace Q484.Tensor
open Q484.Smooth

variable {J : Type} {U X A I Y r₁ n : ℕ}

theorem actualRankNat (w : ℕ) (hw : 0 < w) (err fee : J → ℕ)
    (hU : 2 ≤ U) (hX : X ≤ A * I * Y) (hsize : A * I * Y ≤ 2^U)
    (hr : r₁ ≤ X / (2 * U^500))
    (he : ∀ j, w * n * err j ≤ X / (4 * U^500))
    (hf : ∀ j, w * n * fee j ≤ X / (4 * U^500)) :
    (∀ j, n * (err j + fee j) ≤ 2^(U^2)) ∧
    (∀ j, ((r₁ + w * (n * (err j + fee j)) : ℕ) : ℝ) ≤
      (A : ℝ) * I * Y * ((U : ℝ)^500)⁻¹) := by
  have hu : 0 < U := by omega
  have hpow : 0 < U^500 := pow_pos hu _
  have bound (j : J) : (r₁ + w * (n * (err j + fee j))) * U^500 ≤ X := by
    have h₁ := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * U^500)).mp hr
    have h₂ := (Nat.le_div_iff_mul_le (by positivity : 0 < 4 * U^500)).mp (he j)
    have h₃ := (Nat.le_div_iff_mul_le (by positivity : 0 < 4 * U^500)).mp (hf j)
    rw [Nat.mul_left_comm] at h₁ h₂ h₃
    rw [← Nat.mul_assoc w n, Nat.mul_add, Nat.add_mul, Nat.add_mul]
    omega
  constructor
  · intro j
    have hu2 : U ≤ U^2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_right _ hu
    calc
      _ ≤ w * (n * (err j + fee j)) := Nat.le_mul_of_pos_left _ hw
      _ ≤ r₁ + w * (n * (err j + fee j)) := Nat.le_add_left _ _
      _ ≤ (r₁ + w * (n * (err j + fee j))) * U^500 := Nat.le_mul_of_pos_right _ hpow
      _ ≤ X := bound j
      _ ≤ 2^U := hX.trans hsize
      _ ≤ 2^(U^2) := Nat.pow_le_pow_right (by decide) hu2
  · intro j
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (U : ℝ)^500)]
    exact_mod_cast (bound j).trans hX

theorem actualRank (x : ℝ) (err fee : J → ℕ)
    (hU : 2 ≤ U) (hX : X ≤ A * I * Y) (hsize : A * I * Y ≤ 2^U)
    (hr : r₁ ≤ X / (2 * U^500))
    (he : ∀ j, (waveIndices x).card * n * err j ≤ X / (4 * U^500))
    (hf : ∀ j, (waveIndices x).card * n * fee j ≤ X / (4 * U^500)) :
    (∀ j, n * (err j + fee j) ≤ 2^(U^2)) ∧
    (∀ j, ((r₁ + (waveIndices x).card * (n * (err j + fee j)) : ℕ) : ℝ) ≤
      (A : ℝ) * I * Y * ((U : ℝ)^500)⁻¹) :=
  actualRankNat (waveIndices x).card (by simp [waveIndices]) err fee hU hX hsize hr he hf

end Q484.Tensor
