import Q484.General.ColumnChart

namespace Q484.General
open MvPolynomial

variable {F X Y W J : Type}

theorem weighted_matrix_bound (S : Finset J) (w : J → ℂ) (U : J → Matrix X Y ℂ)
    {B b : ℝ} (hw : ∑ j ∈ S, ‖w j‖ ≤ B) (hb : 0 ≤ b)
    (hU : ∀ j ∈ S, ∀ x y, ‖U j x y‖ ≤ b) :
    ∀ x y, ‖(∑ j ∈ S, w j • U j) x y‖ ≤ B * b := by
  intro x y
  rw [Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hw hb))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Matrix.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hU j hj x y) (norm_nonneg _)

theorem weighted_approx [Field F] [Fintype X] [DecidableEq X]
    (Z : J → Matrix X X F) (U : J → Matrix X X ℂ) (w : J → MvPolynomial W F)
    (τ : F →+* ℂ) (a : W → F) (S : Finset J) {r : ℕ} {b α B : ℝ}
    (h : ∀ j ∈ S, ∃ L E : Matrix X X ℂ, (Z j).map τ = U j + L + E ∧
      L.rank ≤ r ∧ (∀ x y, ‖U j x y‖ ≤ b) ∧ ∀ x y, ‖E x y‖ ≤ α)
    (hw : ∑ j ∈ S, ‖τ (eval a (w j))‖ ≤ B) (hb : 0 ≤ b) (hα : 0 ≤ α) :
    ∃ L E : Matrix X X ℂ,
      ((∑ j ∈ S, w j • (Z j).map C).map (eval a)).map τ =
        (∑ j ∈ S, τ (eval a (w j)) • U j) + L + E ∧
      L.rank ≤ S.card * r ∧
      (∀ x y, ‖(∑ j ∈ S, τ (eval a (w j)) • U j) x y‖ ≤ B * b) ∧
      ∀ x y, ‖E x y‖ ≤ B * α := by
  have hc (j : J) : ((Z j).map C).map (eval a) = Z j := by
    ext x y
    simp
  obtain ⟨L,E,he,hr,hE⟩ := column_poly τ a (fun j => (Z j).map C)
    (fun j => eval a (w j)) 0 U (fun _ => r) (fun _ => α) S (by
      intro j hj
      obtain ⟨P,Q,hp,hr,_,hq⟩ := h j hj
      rw [hc]
      exact ⟨P,Q,hp,hr,hq⟩)
  refine ⟨L,E,?_,by simpa using hr,weighted_matrix_bound S _ U hw hb ?_,?_⟩
  · have heq : ((∑ j ∈ S, w j • (Z j).map C).map (eval a)).map τ =
        (((∑ j ∈ S, (C (eval a (w j)) : MvPolynomial W F) • (Z j).map C) +
           (0 : Matrix X X F).map C).map (eval a)).map τ := by
      ext x y
      simp [Matrix.sum_apply, map_sum]
    rw [heq, he]
    have hz : (0 : Matrix X X F).map τ = 0 := by ext x y; simp
    rw [hz, add_zero]
  · intro j hj
    obtain ⟨_,_,_,_,hu,_⟩ := h j hj
    exact hu
  · intro x y
    refine (hE x y).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hw hα

end Q484.General
