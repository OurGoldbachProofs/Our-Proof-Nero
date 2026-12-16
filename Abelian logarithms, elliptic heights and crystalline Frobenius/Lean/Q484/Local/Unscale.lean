import Q484.Local.LiftScale

namespace Q484.Local

variable {K I J : Type*} [NormedField K] [Fintype I] [Fintype J]

/-- The exact factorization is over the receiving field, with the
inner dimension supplied by the maximal minor. Specialize E to
L - original + sample * (1 - correction) for replacement_bounds. -/
theorem unscaledLiftBounds
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {π : K} {L P : ℝ} (hL : 0 < L)
    (hp : ‖π‖ = Real.exp (-L * Real.log 2)) (e : ℕ)
    (E : Matrix I I K) (A A' : Matrix I J K) (B B' : Matrix J I K)
    (hE : E = A * B) (hJ : Fintype.card J ≤ E.rank)
    (ha : ∀ i k, ‖A' i k‖ ≤ 1) (hb : ∀ k j, ‖(π ^ e • B) k j‖ ≤ 1)
    (da : ∀ i k, ‖(π ^ e • A) i k - A' i k‖ ≤ ‖π‖ ^ (2 * e + ⌈40 * P / L⌉₊ + 1))
    (db : ∀ k j, ‖(π ^ e • B) k j - B' k j‖ ≤ ‖π‖ ^ (2 * e + ⌈40 * P / L⌉₊ + 1)) :
    ((π ^ e)⁻¹ • A' * ((π ^ e)⁻¹ • B')).rank ≤ E.rank ∧
    ∀ i j, ‖(E - (π ^ e)⁻¹ • A' * ((π ^ e)⁻¹ • B')) i j‖ ≤ (2 : ℝ) ^ (-40 * P) := by
  have hn : π ≠ 0 := norm_pos_iff.mp (hp.symm ▸ Real.exp_pos (-L * Real.log 2))
  refine ⟨(Matrix.rank_mul_le_left _ _).trans
    (((π ^ e)⁻¹ • A').rank_le_card_width.trans hJ), ?_⟩
  intro i j
  have hd := (scaledProductPrecision ultra hL hp e (π ^ e • A) A'
    (π ^ e • B) B' ha hb da db).2 i j
  rw [hE, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    two_mul, pow_add] at hd
  refine le_trans (le_of_eq (congrArg (fun x : K => ‖x‖) ?_)) hd
  field_simp <;> ring

end Q484.Local
