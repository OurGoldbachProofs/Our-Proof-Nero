import Mathlib

namespace Q484.Signed
open MvPolynomial
noncomputable section

variable {I F L : Type*} {ι : I → Type*} [Field F] [Field L] [Algebra F L]

def cmPairMark {α R : Type*} [CommRing R] (v : α → R) : Sym2 α → R :=
  Sym2.lift ⟨fun i j => v i * v j, fun _ _ => mul_comm _ _⟩

def cmMarks (l n μ : I → F) (q : ∀ i, ι i → L) (H : ∀ i, Sym2 (ι i) → L)
    (z : Σ i, ι i ⊕ Sym2 (ι i)) : L :=
  Sum.elim (fun j => algebraMap F L (l z.1) * q z.1 j)
    (fun s => algebraMap F L (n z.1) * H z.1 s +
      algebraMap F L (l z.1) * algebraMap F L (μ z.1) * cmPairMark (q z.1) s) z.2

private theorem cmPairMark_aeval {α σ : Type*} (x : σ → L)
    (v : α → MvPolynomial σ F) (w : α → L)
    (h : ∀ i, aeval x (v i) = w i) (s : Sym2 α) :
    aeval x (cmPairMark v s) = cmPairMark w s := by
  induction s using Sym2.inductionOn with
  | _ i j =>
    change aeval x (v i * v j) = w i * w j
    rw [map_mul, h, h]

set_option maxHeartbeats 600000 in
/-- Undo the changes of frame simultaneously, including for infinitely many blocks. -/
theorem cm_undo (l n μ : I → F) (hl : ∀ i, l i ≠ 0) (hn : ∀ i, n i ≠ 0)
    (q : ∀ i, ι i → L) (H : ∀ i, Sym2 (ι i) → L)
    (hx : AlgebraicIndependent F (cmMarks l n μ q H)) :
    AlgebraicIndependent F (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (q z.1) (H z.1) z.2) := by
  let v (i : I) (j : ι i) : MvPolynomial (Σ k, ι k ⊕ Sym2 (ι k)) F :=
    C ((l i)⁻¹) * X ⟨i, Sum.inl j⟩
  let f (z : Σ i, ι i ⊕ Sym2 (ι i)) : MvPolynomial (Σ k, ι k ⊕ Sym2 (ι k)) F :=
    Sum.elim (v z.1) (fun s => C ((n z.1)⁻¹) *
      (X ⟨z.1, Sum.inr s⟩ - C (l z.1) * C (μ z.1) * cmPairMark (v z.1) s)) z.2
  have he (a : ∀ i, ι i → L) (b : ∀ i, Sym2 (ι i) → L) :
      (fun z => aeval (cmMarks l n μ a b) (f z)) =
      (fun z : Σ i, ι i ⊕ Sym2 (ι i) => Sum.elim (a z.1) (b z.1) z.2) := by
    have hv (i : I) (j : ι i) : aeval (cmMarks l n μ a b) (v i j) = a i j := by
      have h : algebraMap F L (l i) ≠ 0 := by simpa using hl i
      simp only [v, map_mul, aeval_C, map_inv₀, aeval_X]
      exact inv_mul_cancel_left₀ h (a i j)
    funext z
    rcases z with ⟨i, j | s⟩
    · exact hv i j
    · have h : algebraMap F L (n i) ≠ 0 := by simpa using hn i
      have hp := cmPairMark_aeval (cmMarks l n μ a b) (v i) (a i) (hv i) s
      simp only [f, Sum.elim_inr, map_mul, map_sub, aeval_C, aeval_X, hp, map_inv₀]
      simp only [cmMarks, Sum.elim_inr, add_sub_cancel_right, inv_mul_cancel_left₀ h]
  have hf : AlgebraicIndependent F f := by
    let x := cmMarks l n μ q H
    apply AlgebraicIndependent.of_aeval (x := cmMarks l n μ
      (fun i j => x ⟨i, Sum.inl j⟩) (fun i s => x ⟨i, Sum.inr s⟩))
    rw [he]
    convert hx using 1
    funext z
    rcases z with ⟨i, j | s⟩ <;> rfl
  rw [← he q H]
  exact hx.aeval_of_algebraicIndependent hf

end
end Q484.Signed
