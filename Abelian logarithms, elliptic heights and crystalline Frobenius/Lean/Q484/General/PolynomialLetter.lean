import Q484.General.AssignedLetter
import Q484.General.ColumnChart

namespace Q484.General
open Q484.Compression Q484.Tensor Q484.Spectral MvPolynomial
variable {F X H A I J V : Type} [Field F] [Fintype X] [DecidableEq X]
  [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1000000

theorem polynomial_letter (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ)
    (hp : p * i = 1) (τ : F →+* ℂ) (a : V → F)
    (op : J → Matrix X X (MvPolynomial V F)) (w : J → F)
    (c : Matrix X X F) (M : J → Matrix X X ℂ) (m : J → A → Matrix H H ℂ)
    (r t : J → ℕ) (ε : J → ℝ) (s : Finset J)
    (h : ∀ j ∈ s, ∃ L E : Matrix X X ℂ,
      ((op j).map (eval a)).map τ = M j + L + E ∧
      L.rank ≤ r j ∧ ∀ x y, ‖E x y‖ ≤ ε j)
    (hr : ∀ j ∈ s, (i * M j * p - repeatedBlock I (Matrix.blockDiagonal (m j))).rank ≤ t j) :
    let P := inclusion (assignedEquiv H A I).toEmbedding
    let U := p * P.transpose
    let R := P * i
    U * R = 1 ∧ ∃ B E : Matrix X X ℂ,
      (((∑ j ∈ s, (C (w j) : MvPolynomial V F) • op j) + c.map C).map (eval a)).map τ =
        B + E ∧ (∀ x y, ‖E x y‖ ≤ ∑ j ∈ s, ‖τ (w j)‖ * ε j) ∧
      ∃ D, R * B * U = assignedBlocks (repeatedInput I (fun b =>
        ∑ j ∈ s, τ (w j) • m j ((Fintype.equivFin A).symm b))) + D ∧
        D.rank ≤ (∑ j ∈ s, t j) + ((c.map τ).rank + ∑ j ∈ s, r j) := by
  intro P U R
  obtain ⟨L,E,he,hl,hε⟩ := column_poly τ a op w c M r ε s h
  let B := ∑ j ∈ s, τ (w j) • M j
  let D := c.map τ + L
  have hd : (i * D * p).rank ≤ (c.map τ).rank + ∑ j ∈ s, r j :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
      ((rankSumBound _ _).trans (Nat.add_le_add le_rfl hl)))
  have hw := weighted_letter i p M m t (fun j => τ (w j)) s hr
  have ht := (rankSumBound _ _).trans (Nat.add_le_add hw hd)
  rw [sub_add_eq_add_sub, ← Matrix.add_mul, ← Matrix.mul_add] at ht
  obtain ⟨hu,hb⟩ := assigned_letter i p hp (B + D) _ _ ht
  refine ⟨hu, B + D, E, ?_, hε, hb⟩
  rw [he]
  simp only [B,D,add_assoc]

end Q484.General
