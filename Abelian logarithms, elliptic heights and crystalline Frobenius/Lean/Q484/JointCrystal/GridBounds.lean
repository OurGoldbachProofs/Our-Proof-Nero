import Q484.JointCrystal.Grid

namespace Q484.JointCrystal
open Q484.Crystal

theorem shearEntryBounds (z : Fin 5 → ℂ) (R : ℝ) (hr : ∀ i, ‖z i‖ ≤ R) :
    ∀ i j, ‖fiveShears z i j‖ ≤ (1 + R)^5 ∧
      ‖(fiveShears z)⁻¹ i j‖ ≤ (1 + R)^5 := by
  have step (A : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ)
      (ha : ∀ i j, ‖A i j‖ ≤ (1 + R)^n) (k : Fin 5) :
      (∀ i j, ‖(A * upperShear (z k)) i j‖ ≤ (1 + R)^(n+1)) ∧
      (∀ i j, ‖(A * lowerShear (z k)) i j‖ ≤ (1 + R)^(n+1)) := by
    have hR := (norm_nonneg _).trans (hr k)
    have mono : (1 + R)^n ≤ (1 + R)^(n+1) := by
      rw [pow_succ, mul_add, mul_one]
      exact le_add_of_nonneg_right (by positivity)
    have plus (i j l : Fin 2) : ‖A i j + A i l * z k‖ ≤ (1 + R)^(n+1) := by
      rw [pow_succ, mul_add, mul_one]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      exact add_le_add (ha i j) (mul_le_mul (ha i l) (hr k) (norm_nonneg _) (by positivity))
    constructor
    · intro i j
      fin_cases j <;> simp [upperShear, Matrix.mul_apply, Fin.sum_univ_two]
      · exact (ha i 0).trans mono
      · rw [add_comm]
        exact plus i 1 0
    · intro i j
      fin_cases j <;> simp [lowerShear, Matrix.mul_apply, Fin.sum_univ_two]
      · exact plus i 0 1
      · exact (ha i 1).trans mono
  have init : ∀ i j, ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ (1 + R)^0 := by
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have h1 := (step _ 0 init 0).1
  simp only [one_mul] at h1
  have h2 := (step _ 1 h1 1).2
  have h3 := (step _ 2 h2 2).1
  have h4 := (step _ 3 h3 3).2
  have hb : ∀ i j, ‖fiveShears z i j‖ ≤ (1 + R)^5 := (step _ 4 h4 4).1
  let A := fiveShears z
  let B := !![A 1 1, -A 0 1; -A 1 0, A 0 0]
  have hd : A.det = 1 := fiveShears_det z
  have hinv : A⁻¹ = B := by
    have hunit : IsUnit A.det := by rw [hd]; exact isUnit_one
    have he : B * A = 1 := by
      rw [Matrix.det_fin_two] at hd
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination hd
    calc
      A⁻¹ = B * A * A⁻¹ := by rw [he, one_mul]
      _ = B := by rw [mul_assoc, Matrix.mul_nonsing_inv _ hunit, mul_one]
  intro i j
  refine ⟨hb i j, ?_⟩
  change ‖A⁻¹ i j‖ ≤ _
  rw [hinv]
  fin_cases i <;> fin_cases j <;> simp [B, A] <;> apply hb

theorem gridShearBounds {N : ℕ} (a : Fin 5 → Fin N) :
    let B := fiveShears (fun i => ((a i).val : ℂ))
    ∀ i j, ‖B i j‖ ≤ (1 + (N : ℝ))^5 ∧ ‖B⁻¹ i j‖ ≤ (1 + (N : ℝ))^5 := by
  apply shearEntryBounds
  intro i
  rw [Complex.norm_natCast]
  exact_mod_cast (a i).isLt.le

end Q484.JointCrystal
