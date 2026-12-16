import Q484.Mixed.LayerPolynomial

namespace Q484.AddChange
open Q484.Mixed MvPolynomial

variable {F : Type} [Field F] {d : ℕ}

private theorem layerTerm (b q : F) (h : ℕ) (m : degreeFiber d h) :
    C b * ∏ i, (C q * X i) ^ m.val i =
      monomial (Finsupp.equivFunOnFinite.symm m.val) (b * q ^ h) := by
  have hid : aeval (R := F) (X : Fin d → MvPolynomial (Fin d) F) =
      AlgHom.id F (MvPolynomial (Fin d) F) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X, AlgHom.id_apply]
  have he := aeval_monomial (X : Fin d → MvPolynomial (Fin d) F)
    (Finsupp.equivFunOnFinite.symm m.val) (b * q ^ h)
  rw [hid, AlgHom.id_apply, Finsupp.prod_fintype _ _ (by simp)] at he
  rw [he]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    show (∑ i, m.val i) = h from m.property]
  change C b * (C q ^ h * ∏ i, X i ^ m.val i) =
    C (b * q ^ h) * ∏ i, X i ^ m.val i
  rw [map_mul, map_pow, mul_assoc]

theorem layerCoeff (B : (Fin d → ℕ) → F) (q : F) (h : ℕ) (a : Fin d →₀ ℕ) :
    (layerPolynomial B q h).coeff a = 0 ∨
      ∃ m : Fin d → ℕ, (∑ i, m i) = h ∧ (layerPolynomial B q h).coeff a = B m * q ^ h := by
  classical
  letI := degreeFiberFintype d h
  unfold layerPolynomial
  simp only [MvPolynomial.coeff_sum, layerTerm, MvPolynomial.coeff_monomial]
  by_cases ha : ∃ m : degreeFiber d h, Finsupp.equivFunOnFinite.symm m.val = a
  · obtain ⟨m,rfl⟩ := ha
    refine Or.inr ⟨m.val,m.property,?_⟩
    rw [Finset.sum_eq_single m]
    · simp
    · intro n _ hn
      have hne : Finsupp.equivFunOnFinite.symm n.val ≠ Finsupp.equivFunOnFinite.symm m.val :=
        fun he => hn (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective he))
      simp [hne, Ne.symm hne]
    · simp
  · left
    apply Finset.sum_eq_zero
    intro m _
    have hne : Finsupp.equivFunOnFinite.symm m.val ≠ a := fun he => ha ⟨m, he⟩
    simp [hne, Ne.symm hne]

end Q484.AddChange
