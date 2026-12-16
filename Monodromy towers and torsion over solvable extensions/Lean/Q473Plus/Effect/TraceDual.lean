import Mathlib

namespace Q473Plus.Effect.TraceDual

variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]

def gram (b : ι → R) (tr : R →+ ℤ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => tr (b i * b j)

def scaledDual (b : ι → R) (tr : R →+ ℤ) (i : ι) : R :=
  (gram b tr).det.sign • ∑ k, (gram b tr).adjugate i k • b k

theorem pairing (b : ι → R) (tr : R →+ ℤ) (i j : ι) :
    tr (scaledDual b tr i * b j) =
      if i = j then ((gram b tr).det.natAbs : ℤ) else 0 := by
  unfold scaledDual
  rw [smul_mul_assoc, map_zsmul, Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_zsmul, smul_eq_mul]
  change (gram b tr).det.sign * ((gram b tr).adjugate * gram b tr) i j = _
  rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    ← mul_assoc, Int.sign_mul_self]
  split <;> simp

theorem separation (b : ι → R) (tr : R →+ ℤ)
    (expansion : ∀ x : R, ∃ c : ι → ℤ, x = ∑ i, c i • b i)
    (cyclic : ∀ x y, tr (x * y) = tr (y * x))
    (hn : (gram b tr).det ≠ 0)
    (x y : R) (h : ∀ j, tr (x * b j) = tr (y * b j)) : x = y := by
  have hall (z : R) : tr (z * (x - y)) = 0 := by
    obtain ⟨d, rfl⟩ := expansion z
    rw [cyclic, sub_mul, map_sub, Finset.mul_sum, Finset.mul_sum]
    simp only [map_sum, mul_smul_comm, map_zsmul, h, sub_self]
  obtain ⟨c, hc⟩ := expansion (x - y)
  have hz (i : ι) : c i = 0 := by
    have hi := hall (scaledDual b tr i)
    rw [hc, Finset.mul_sum, map_sum] at hi
    simp only [mul_smul_comm, map_zsmul, pairing] at hi
    have hn' : ((gram b tr).det.natAbs : ℤ) ≠ 0 := by simp [hn]
    have hm : c i * ((gram b tr).det.natAbs : ℤ) = 0 := by simpa using hi
    exact (mul_eq_zero.mp hm).resolve_right hn'
  apply sub_eq_zero.mp
  rw [hc]
  simp [hz]

/-- The action identity required by the averaging formula. The scaled
dual basis is on the left of the input of the trace. -/
theorem transpose_action (b dual : ι → R) (tr : R →+ ℤ) (Δ : ℤ)
    (pair : ∀ i j, tr (dual i * b j) = if i = j then Δ else 0)
    (separates : ∀ x y : R, (∀ j, tr (x * b j) = tr (y * b j)) → x = y)
    (a : R) (coeff : ι → ι → ℤ) (left : ∀ i, a * b i = ∑ j, coeff j i • b j)
    (j : ι) : dual j * a = ∑ i, coeff j i • dual i := by
  apply separates
  intro k
  rw [mul_assoc, left, Finset.mul_sum, Finset.sum_mul, map_sum, map_sum]
  simp only [mul_smul_comm, smul_mul_assoc, map_zsmul, pair]
  simp

/-- The regular trace normalisation forces the product of the scaled
tensor to be the same multiple of the identity. -/
theorem product (b dual : ι → R) (tr : R →+ ℤ) (Δ : ℕ)
    (pair : ∀ i j, tr (dual i * b j) = if i = j then (Δ : ℤ) else 0)
    (separates : ∀ x y : R, (∀ j, tr (x * b j) = tr (y * b j)) → x = y)
    (cyclic : ∀ x y, tr (x * y) = tr (y * x))
    (coeff : ι → ι → ι → ℤ)
    (mult : ∀ j i, b j * b i = ∑ k, coeff j k i • b k)
    (regular : ∀ j, tr (b j) = ∑ i, coeff j i i) :
    ∑ i, b i * dual i = (Δ : R) := by
  apply separates
  intro j
  rw [Finset.sum_mul, map_sum, ← nsmul_eq_mul, map_nsmul, regular, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, cyclic, mul_assoc, mult, Finset.mul_sum, map_sum]
  simp only [mul_smul_comm, map_zsmul, pair]
  simp [mul_comm]

end Q473Plus.Effect.TraceDual
