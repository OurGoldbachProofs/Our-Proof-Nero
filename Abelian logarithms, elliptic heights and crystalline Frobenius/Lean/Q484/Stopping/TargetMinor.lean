import Q484.Stopping.ColumnBasis

namespace Q484.Stopping

theorem target_minor {κ : Type} [Fintype κ] {n : ℕ}
    (A : Matrix κ (Fin n) ℤ) (B : Matrix (Fin n) κ ℤ) (h : B * A = 1) :
    ∃ f : Fin n → κ, (A.submatrix f id).det ≠ 0 := by
  let a : Fin n → κ → ℤ := fun i k => A k i
  have he (j i : Fin n) :
      integralForm ℂ (a i) (fun k => (B j k : ℂ)) = if j = i then 1 else 0 := by
    rw [integralForm_int_cast]
    have hs : ∑ k, a i k * B j k = (B * A) j i := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hs, h, Matrix.one_apply]
    split <;> simp
  have hi : LinearIndependent ℂ (fun i => integralForm ℂ (a i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have hj := LinearMap.congr_fun hc (fun k => (B j k : ℂ))
    simpa [LinearMap.sum_apply, he, mul_ite] using hj
  obtain ⟨f, hf⟩ := integralForm_column_basis a hi
  refine ⟨f, ?_⟩
  intro hz
  apply hf
  change ((Int.castRingHom ℂ).mapMatrix (A.submatrix f id).transpose).det = 0
  rw [← RingHom.map_det, Matrix.det_transpose, hz, map_zero]

end Q484.Stopping
