import Q484.AddBounds.Cross

open MvPolynomial
namespace Q484.AddChange
variable {K I J W L : Type} [Field K] [Field L] [Algebra K L]

theorem substitute (P : J → MvPolynomial W K) (Q : MvPolynomial (I ⊕ J) K) :
    ∃ T : MvPolynomial ((I ⊕ J) ⊕ W) K, ∀ (L : Type) [Field L] [Algebra K L]
      (x : I → L) (y : J → L) (z : W → L),
      aeval (Sum.elim (Sum.elim x y) z) T =
      aeval (Sum.elim x (fun j => y j + aeval z (P j))) Q := by
  let f : I ⊕ J → MvPolynomial ((I ⊕ J) ⊕ W) K :=
    Sum.elim (fun i => X (Sum.inl (Sum.inl i)))
      (fun j => X (Sum.inl (Sum.inr j)) + aeval (fun w => X (Sum.inr w)) (P j))
  refine ⟨aeval f Q, ?_⟩
  intro L _ _ x y z
  let u := Sum.elim (Sum.elim x y) z
  have h : (fun v => aeval u (f v)) = Sum.elim x (fun j => y j + aeval z (P j)) := by
    funext v
    cases v with
    | inl i => simp [f,u]
    | inr j =>
      simp only [f, Sum.elim_inr, map_add, aeval_X]
      rw [AddBounds.eval_aeval]
      simp [u]
  exact (AddBounds.eval_aeval (aeval u) f Q).trans
    (congrArg (fun v => aeval v Q) h)

end Q484.AddChange
