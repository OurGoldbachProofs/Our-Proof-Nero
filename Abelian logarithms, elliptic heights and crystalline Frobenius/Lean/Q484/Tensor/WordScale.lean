import Q484.Tensor.LocalLoss

namespace Q484.Tensor

theorem grid_bound {K I J : Type*} [NormedField K] [Fintype I] [Fintype J]
    (T : I → J → K) : ∃ b : ℝ, 0 < b ∧ ∀ i j, ‖T i j‖ ≤ b := by
  classical
  refine ⟨1 + ∑ i, ∑ j, ‖T i j‖, by positivity, fun i j => ?_⟩
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact (Finset.single_le_sum (f := fun k => ‖T i k‖)
    (fun k _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l => ∑ k, ‖T l k‖)
        (fun l _ => by positivity) (Finset.mem_univ i))

theorem word_scale {F K : Type*} [Field F] [NormedField K]
    (σ : F →+* K) (q : ℕ) (η : F) (P b δ B : ℝ) (n t : ℕ)
    (hη : ‖σ η‖ ≤ (2 : ℝ)^P)
    (hd : δ ≤ (2 : ℝ)^(-(30 * P))) (hb : 0 ≤ B) (hB : B ≤ (2 : ℝ)^b)
    (h : b * ((n : ℝ) + (n + 1 : ℝ) * t) ≤ 29 * P) :
    ‖σ ((2 : F)^q * η)‖ * (δ * B^n * (B^(n+1))^t) ≤ ‖σ ((2 : F)^q)‖ := by
  have hx : δ * B^n * (B^(n+1))^t ≤ (2 : ℝ)^(-P) := by
    refine le_trans ?_ (local_loss P b n t h)
    exact mul_le_mul (mul_le_mul hd (pow_le_pow_left₀ hb hB n) (by positivity)
      (by positivity)) (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ hb hB (n+1)) t) (by positivity) (by positivity)
  rw [map_mul, norm_mul, mul_assoc]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  calc
    _ ≤ ‖σ η‖ * (2 : ℝ)^(-P) := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ ≤ (2 : ℝ)^P * (2 : ℝ)^(-P) := mul_le_mul_of_nonneg_right hη (by positivity)
    _ = 1 := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]

theorem scaled_residual {F K : Type*} [Field F] [NormedField K]
    (σ : F →+* K) (q : ℕ) (η : F) (P R : ℝ)
    (hη : ‖σ η‖ ≤ (2 : ℝ)^P) (hr : R ≤ (2 : ℝ)^(-P)) :
    ‖σ ((2 : F)^q * η)‖ * R ≤ ‖σ ((2 : F)^q)‖ := by
  rw [map_mul, norm_mul, mul_assoc]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  calc
    _ ≤ ‖σ η‖ * (2 : ℝ)^(-P) := mul_le_mul_of_nonneg_left hr (norm_nonneg _)
    _ ≤ (2 : ℝ)^P * (2 : ℝ)^(-P) := mul_le_mul_of_nonneg_right hη (by positivity)
    _ = 1 := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]

theorem propagated_residual (m P : ℝ) (r n t : ℕ) (hm : 0 ≤ m) (hp : 0 ≤ P)
    (budget : m * ((r : ℝ) + 2) * ((n : ℝ) + (n + 1 : ℝ) * t + 1) ≤ 29 * P) :
    let M := (2 : ℝ)^m
    let B := M * M^(r+1)
    M * ((2 : ℝ)^(-(30 * P)) * M^r) * B^n * (B^(n+1))^t ≤ (2 : ℝ)^(-P) := by
  intro M B
  have h2 : (0 : ℝ) < 2 := by norm_num
  have pow2 (x : ℝ) (k : ℕ) : ((2 : ℝ)^x)^k = (2 : ℝ)^(x*k) := by
    rw [Real.rpow_mul h2.le, Real.rpow_natCast]
  unfold B M
  rw [pow2, pow2, ← Real.rpow_add h2, ← Real.rpow_add h2,
    ← Real.rpow_add h2, pow2, pow2, pow2, ← Real.rpow_add h2, ← Real.rpow_add h2]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

end Q484.Tensor
