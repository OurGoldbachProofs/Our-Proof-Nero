import Q484.General.SharedShiftSum
import Q484.General.PolynomialLetter
namespace Q484.General
open Q484.Compression Q484.Tensor Q484.Spectral MvPolynomial
variable {F X H A I J V : Type} [Field F] [Fintype X] [DecidableEq X]
  [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1000000

theorem shared_polynomial_letter (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ)
    (hp : p * i = 1) (τ : F →+* ℂ) (a : V → F)
    (op : J → Matrix X X (MvPolynomial V F)) (w : J → F)
    (c : Matrix X X F) (M : J → Matrix X X ℂ) (m : J → A → Matrix H H ℂ)
    (r t : J → ℕ) (ε : J → ℝ) (s : Finset J)
    (corr : Matrix X X F) (lift : J → Matrix X X F) (η : J → ℝ)
    (hlift : ∀ j ∈ s, ∀ x y, ‖(lift j).map τ x y‖ ≤ η j)
    (h : ∀ j ∈ s, ∃ L E : Matrix X X ℂ,
      ((op j).map (eval a)).map τ = M j + L + E ∧
      L.rank ≤ r j ∧ ∀ x y, ‖E x y‖ ≤ ε j)
    (hr : ∀ j ∈ s, (i * M j * p - repeatedBlock I (Matrix.blockDiagonal (m j))).rank ≤ t j) :
    let P := inclusion (assignedEquiv H A I).toEmbedding
    let U := p * P.transpose
    let R := P * i
    U * R = 1 ∧ ∃ B E : Matrix X X ℂ,
      (((∑ j ∈ s, (C (w j) : MvPolynomial V F) • (op j * corr.map C + (lift j).map C)) + c.map C).map (eval a)).map τ =
        B + E ∧ (∀ x y, ‖E x y‖ ≤ ∑ j ∈ s, ‖τ (w j)‖ * (ε j + η j)) ∧
      ∃ D, R * B * U = assignedBlocks (repeatedInput I (fun b =>
        ∑ j ∈ s, τ (w j) • m j ((Fintype.equivFin A).symm b))) + D ∧
        D.rank ≤ (∑ j ∈ s, t j) + ((c.map τ).rank + ∑ j ∈ s, r j) + (corr.map τ - 1).rank := by
  intro P U R
  obtain ⟨hu,B,E,hB,hE,D,hD,hrank⟩ := polynomial_letter i p hp τ a op w c M m r t ε s h hr
  let L := (∑ j ∈ s, τ (w j) • ((op j).map (eval a)).map τ) * (corr.map τ - 1)
  refine ⟨hu,B + L,E + ∑ j ∈ s, τ (w j) • (lift j).map τ,?_,?_,D + R * L * U,?_,?_⟩
  · rw [shared_shift_sum, hB]
    unfold L
    abel
  · intro x y
    rw [Matrix.add_apply]
    simp only [mul_add,Finset.sum_add_distrib]
    exact (norm_add_le _ _).trans (add_le_add (hE x y) (shared_shift_error τ s w lift η hlift x y))
  · rw [Matrix.mul_add,Matrix.add_mul,hD,add_assoc]
  · exact (rankSumBound _ _).trans (Nat.add_le_add hrank
      ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
        (Matrix.rank_mul_le_right _ _))))
end Q484.General
