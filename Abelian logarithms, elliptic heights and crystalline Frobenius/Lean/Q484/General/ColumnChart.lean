import Q484.Upper.ShiftChart
import Q484.Tensor.Rank

namespace Q484.General
open Q484.Upper Q484.Smooth Q484.Readout Q484.Arch MvPolynomial
open scoped Classical

variable {F X V J : Type} [Field F] [Fintype X] [DecidableEq X]

theorem column_op_eval (τ : F →+* ℂ) (a : V → F)
    (shift : Matrix X X (MvPolynomial V F)) (corr lift : Matrix X X F) :
    ((shift * corr.map C + lift.map C).map (eval a)).map τ =
      (shift.map (eval a)).map τ * corr.map τ + lift.map τ := by
  ext i j
  simp [Matrix.mul_apply, map_sum]

theorem column_op_chart {Y : Type} [Fintype Y] [DecidableEq Y]
    {k N r : ℕ} [NeZero N] {ε B : ℝ}
    (τ : F →+* ℂ) (a : V → F) (shift : Matrix X X (MvPolynomial V F))
    (corr lift : Matrix X X F) (A : Matrix X (Y × (Fin k → Fin N)) ℂ)
    (D : Matrix (Y × (Fin k → Fin N)) X ℂ) (u : Fin k → ℤ)
    (chart : ShiftChart τ ((shift * corr.map C + lift.map C).map (eval a)) A u r ε)
    (had : A * D = 1) (hp : ∀ i j, ‖(A * blockShiftLetter N Y u * D) i j‖ ≤ B) :
    ∃ L E : Matrix X X ℂ,
      (shift.map (eval a)).map τ * corr.map τ + lift.map τ =
        A * blockShiftLetter N Y u * D + L + E ∧
      L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  rw [← column_op_eval]
  exact chart.approx D had hp

theorem column_corrected {r : ℕ} {ε : ℝ}
    (τ : F →+* ℂ) (a : V → F) (shift : Matrix X X (MvPolynomial V F))
    (corr lift : Matrix X X F) (M : Matrix X X ℂ)
    (hs : ∃ L E : Matrix X X ℂ, (shift.map (eval a)).map τ = M + L + E ∧
      L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ ε)
    {δ : ℝ} (hc : ∀ j, (∑ i, ε * ‖τ (corr i j)‖) ≤ δ) :
    ∃ L E : Matrix X X ℂ,
      ((shift * corr.map C + lift.map C).map (eval a)).map τ =
        (M * corr.map τ + lift.map τ) + L + E ∧
      L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ := by
  obtain ⟨L,E,he,hr,hε⟩ := hs
  refine ⟨L * corr.map τ, E * corr.map τ, ?_, (Matrix.rank_mul_le_left _ _).trans hr, ?_⟩
  · rw [column_op_eval, he, add_mul, add_mul]
    abel
  · intro i j
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (hc j))
    intro k _
    rw [norm_mul, Matrix.map_apply]
    exact mul_le_mul_of_nonneg_right (hε i k) (norm_nonneg _)

theorem column_poly (τ : F →+* ℂ) (a : V → F)
    (op : J → Matrix X X (MvPolynomial V F)) (w : J → F)
    (c : Matrix X X F) (M : J → Matrix X X ℂ) (r : J → ℕ) (ε : J → ℝ)
    (s : Finset J)
    (h : ∀ j ∈ s, ∃ L E : Matrix X X ℂ,
      ((op j).map (eval a)).map τ = M j + L + E ∧
      L.rank ≤ r j ∧ ∀ x y, ‖E x y‖ ≤ ε j) :
    ∃ L E : Matrix X X ℂ,
      (((∑ j ∈ s, (C (w j) : MvPolynomial V F) • op j) + c.map C).map (eval a)).map τ =
        ((∑ j ∈ s, τ (w j) • M j) + c.map τ) + L + E ∧
      L.rank ≤ ∑ j ∈ s, r j ∧ ∀ x y, ‖E x y‖ ≤ ∑ j ∈ s, ‖τ (w j)‖ * ε j := by
  have he : (((∑ j ∈ s, (C (w j) : MvPolynomial V F) • op j) + c.map C).map
      (eval a)).map τ = (∑ j ∈ s, τ (w j) • ((op j).map (eval a)).map τ) + c.map τ := by
    ext x y
    simp [Matrix.sum_apply, map_sum]
  rw [he]
  clear he
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨L,E,he,hr,hε⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨P,Q,hp,hpr,hq⟩ := h i (Finset.mem_insert_self _ _)
    refine ⟨τ (w i) • P + L, τ (w i) • Q + E, ?_, ?_, ?_⟩
    · rw [Finset.sum_insert hi, Finset.sum_insert hi, add_assoc, he, hp, smul_add, smul_add]
      abel
    · rw [Finset.sum_insert hi]
      have hP : (τ (w i) • P).rank ≤ P.rank := by
        simpa only [smul_mul_assoc, one_mul] using
          Matrix.rank_mul_le_right (τ (w i) • (1 : Matrix X X ℂ)) P
      exact (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add (hP.trans hpr) hr)
    · intro x y
      rw [Finset.sum_insert hi, Matrix.add_apply, Matrix.smul_apply]
      apply (norm_add_le _ _).trans
      rw [norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hq x y) (norm_nonneg _)) (hε x y)

end Q484.General
