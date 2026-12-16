import Q484.Smooth.SliceDen
import Q484.Smooth.SliceSize

namespace Q484.Smooth

variable {R K α I : Type*} [CommRing R] [Field K] [Algebra R K]
    [Fintype I] [DecidableEq I] {J : Ideal R} {L : ℕ}

theorem wordDen (Z : α → Matrix I I K)
    (hz : ∀ t i j, IdealClears J (Z t i j))
    (v : List α) (hv : v.length ≤ L) (i j : I) :
    IdealClears (J ^ L) ((v.map Z).prod i j) := by
  have hi : ∀ a b, IdealClears (1 : Ideal R) ((1 : Matrix I I K) a b) := by
    intro a b r _
    rw [Matrix.one_apply]
    split
    · exact ⟨r, mul_one _⟩
    · exact ⟨0, by simp⟩
  have h := sliceInput_den Z (1 : Matrix I I K) hz hi v i j
  rw [Matrix.mul_one, mul_one] at h
  exact h.restrict (Ideal.pow_le_pow_right hv)

theorem wordSize (Z : α → Matrix I I K) (τ : K →+* ℂ)
    {B : ℝ} (hb : 0 ≤ B) (hz : ∀ t i j, ‖τ (Z t i j)‖ ≤ B)
    (v : List α) (hv : v.length ≤ L) (i j : I) :
    ‖τ ((v.map Z).prod i j)‖ ≤ ((Fintype.card I : ℝ) * B + 1)^L := by
  have hi : ∀ a b, ‖τ ((1 : Matrix I I K) a b)‖ ≤ 1 := by
    intro a b
    rw [Matrix.one_apply]
    split <;> simp
  have h := sliceInput_size Z (1 : Matrix I I K) τ hb hz hi v i j
  rw [Matrix.mul_one, mul_one, ← mul_pow] at h
  have hp : 0 ≤ (Fintype.card I : ℝ) * B := by positivity
  exact h.trans ((pow_le_pow_left₀ hp (le_add_of_nonneg_right zero_le_one) v.length).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_left hp) hv))

end Q484.Smooth
