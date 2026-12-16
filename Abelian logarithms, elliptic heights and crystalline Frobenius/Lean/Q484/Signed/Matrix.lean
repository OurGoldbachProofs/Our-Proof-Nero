import Mathlib

namespace Q484.Signed

variable {K : Type*} [Field K]

/- Q484, lines 3445–3486. The slope input here is the absence of roots
   of the characteristic polynomial over the coefficient field. -/
theorem signedFrobEntries (p a A B C D : K)
    (ht : A + D = a / p) (hd : A * D - B * C = 1 / p)
    (hs : ∀ t : K, t ^ 2 - a / p * t + 1 / p ≠ 0) :
    B ≠ 0 ∧ D = a / p - A ∧ C = (A * (a / p - A) - 1 / p) / B := by
  have hB : B ≠ 0 := by
    intro h
    apply hs A
    rw [← ht, ← hd, h]
    ring
  refine ⟨hB, ?_, ?_⟩
  · rw [← ht]
    ring
  · apply (eq_div_iff hB).2
    rw [← ht, ← hd]
    ring

theorem signedRootRows (p α β : K) (hp : p ≠ 0) (h : α * β = p) :
    -(β ^ 2) / p ^ 2 = -(α⁻¹ ^ 2) ∧
    -(α ^ 2) / p ^ 2 = -(β⁻¹ ^ 2) ∧
    β ^ 3 / p ^ 2 = p * α⁻¹ ^ 3 ∧
    α ^ 3 / p ^ 2 = p * β⁻¹ ^ 3 := by
  subst p
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

def signedMatrix (p a : K) : Matrix (Fin 2) (Fin 2) K :=
  !![p - (a - 1)^2, 2 - a; 2 - a, (1 - p) / p]

theorem signedMatrix_eq (p a : K) (hp : p ≠ 0) :
    !![(-1 : K), 0; 0, 1 / p] * (!![a, 1; -p, 0] - 1)^2 =
      signedMatrix p a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [signedMatrix, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    field_simp <;> ring

/-- Columns of the signed basis are -φ²ω and pφ³ω in (ω, φω). -/
theorem signedChange (p a : K) (hp : p ≠ 0) :
    let F : Matrix (Fin 2) (Fin 2) K := !![0, -(1 / p); 1, a / p]
    F ^ 2 * !![-1, 0; 0, p] * signedMatrix p a = (1 - F) ^ 2 := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [signedMatrix, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    field_simp <;> ring

theorem signedMatrix_det (p a : K) (hp : p ≠ 0) :
    (signedMatrix p a).det = -((p + 1 - a)^2) / p := by
  simp [signedMatrix, Matrix.det_fin_two]
  field_simp
  ring

def signedSlope (A B u v : K) := (A - v / u) / B

theorem signedSlope_ne (A B u v w z : K) (hu : u ≠ 0) (hw : w ≠ 0)
    (hB : B ≠ 0) (hdet : u * z - v * w ≠ 0) :
    signedSlope A B u v ≠ signedSlope A B w z := by
  intro h
  unfold signedSlope at h
  have he := congrArg (fun t : K => t * B) h
  simp only [div_mul_cancel₀ _ hB] at he
  have e : v / u = z / w := by linear_combination -he
  apply hdet
  exact sub_eq_zero.mpr ((mul_comm u z).trans ((div_eq_div_iff hu hw).mp e).symm)

theorem signedPairing (A B u v x y : K) (hu : u ≠ 0) (hB : B ≠ 0) :
    u * (x + y * (A - B * signedSlope A B u v)) = u * x + v * y := by
  unfold signedSlope
  field_simp
  ring

end Q484.Signed
