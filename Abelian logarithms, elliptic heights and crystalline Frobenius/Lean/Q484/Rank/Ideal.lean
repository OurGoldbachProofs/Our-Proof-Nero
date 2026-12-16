import Mathlib

namespace Q484.Rank

open MvPolynomial

/-- §9, lines 3978–3996. In coordinates adapted to the Lie subspace,
the vanishing coordinates generate the entire ideal of relations. -/
theorem ker_aeval_sum {R A ι κ : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (x : ι ⊕ κ → A)
    (hl : AlgebraicIndependent R (fun i : ι => x (.inl i)))
    (hr : ∀ j : κ, x (.inr j) = 0) :
    RingHom.ker (aeval x : MvPolynomial (ι ⊕ κ) R →ₐ[R] A) =
      Ideal.span (Set.range (fun j : κ => (X (Sum.inr j) : MvPolynomial (ι ⊕ κ) R))) := by
  let I := Ideal.span (Set.range (fun j : κ => (X (Sum.inr j) : MvPolynomial (ι ⊕ κ) R)))
  let project : MvPolynomial (ι ⊕ κ) R →ₐ[R] MvPolynomial ι R :=
    aeval (Sum.elim X (fun _ => 0))
  let leftEval : MvPolynomial ι R →ₐ[R] A := aeval (fun i : ι => x (.inl i))
  have factor : leftEval.comp project = aeval x := by
    ext i
    cases i <;> simp [project, leftEval, hr]
  let q := Ideal.Quotient.mkₐ R I
  let liftLeft : MvPolynomial ι R →ₐ[R] (MvPolynomial (ι ⊕ κ) R ⧸ I) :=
    aeval (fun i : ι => q (X (.inl i)))
  have factorQ : liftLeft.comp project = q := by
    ext i
    cases i with
    | inl i => simp [project, liftLeft]
    | inr j =>
      have hz : q (X (.inr j)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
      simp [project, hz]
  apply le_antisymm
  · intro f hf
    have he : leftEval (project f) = 0 := by
      change (leftEval.comp project) f = 0
      rw [factor]
      exact hf
    have hinj : Function.Injective leftEval := hl
    have hp : project f = 0 := hinj (he.trans (map_zero leftEval).symm)
    change f ∈ I
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q f = 0
    rw [← factorQ, AlgHom.comp_apply, hp, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change (aeval x : MvPolynomial (ι ⊕ κ) R →ₐ[R] A) (X (.inr j)) = 0
    rw [aeval_X, hr]

end Q484.Rank
