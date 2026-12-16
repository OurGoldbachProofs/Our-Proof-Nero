import Q484.Signed.CMMarkShearMap

namespace Q484.Signed

variable {ι K : Type} [Fintype ι] [CommRing K]
    (S : Finset (ι → ℕ)) (A : ↥S → K) (P : ι → Polynomial (MvPolynomial ι K))

noncomputable def cmShearSubstitution : Polynomial (MvPolynomial ι K) :=
  ∑ t : ↥S, Polynomial.C (MvPolynomial.C (A t)) * ∏ i, P i ^ t.val i

theorem cm_shear_substitution_coeff (u : ι → ℕ) (k : ℕ) :
    ((cmShearSubstitution S A P).coeff k).coeff (Finsupp.equivFunOnFinite.symm u) =
      ∑ t : ↥S, A t * cmShearCoeff P t.val u k := by
  simp only [cmShearSubstitution, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, cmShearCoeff]

theorem cm_shear_substitution_eval :
    cmShearSubstitution S A P =
      MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) P
        (∑ t : ↥S, MvPolynomial.C (A t) * ∏ i, MvPolynomial.X i ^ t.val i) := by
  simp only [cmShearSubstitution, map_sum, map_mul, map_prod, map_pow,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply]

theorem cm_shear_substitution_monomial [DecidableEq ι] :
    cmShearSubstitution S A P =
      MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) P
        (∑ t : ↥S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.val) (A t)) := by
  rw [cm_shear_substitution_eval]
  apply congrArg
  refine Finset.sum_congr rfl ?_
  intro t _
  have he : Finsupp.indicator Finset.univ (fun i _ => t.val i) =
      Finsupp.equivFunOnFinite.symm t.val := by
    ext i
    simp
  rw [MvPolynomial.prod_X_pow, he, MvPolynomial.C_mul_monomial, mul_one]

end Q484.Signed
