import Q484.Signed.CMMarkShearedSymbol
import Q484.Signed.CMMarkShearSubstitution
import Q484.Signed.CMMarkShearMonomial

namespace Q484.Signed
open Q484.HeightGrid

theorem cm_sheared_symbol_substitute {I T F Z : Type} [Field F] {m : ℕ}
    (S : Finset (Fin m → ℕ))
    (P : Fin m → Polynomial (MvPolynomial (Fin m) (MvPolynomial (MarkParam I T) F)))
    (W : ↥S → MarkSeries I T F Z) (c : I → F) (J cut : ℕ) (u : Fin m → ℕ)
    (hd : ∀ i, (P i).natDegree ≤ 2) (hs : ∀ t ∈ S, ∑ a, t a ≤ J) :
    cmShearedSymbol S P W c J cut u =
      ∑ h ∈ Finset.range (cut+1), ∑ k ∈ Finset.range (cut-h+1),
        (((MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) P
          (∑ t : ↥S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.val)
            ((W t).layer c h))).coeff k).coeff (Finsupp.equivFunOnFinite.symm u)) := by
  classical
  unfold cmShearedSymbol
  refine Finset.sum_congr rfl fun h hh => ?_
  have hn := Finset.mem_range.mp hh
  let f := fun k => ∑ t : ↥S, (W t).layer c h * cmShearCoeff P t.val u k
  trans ∑ k ∈ Finset.range (cut-h+1), f k
  · rw [← Finset.sum_filter]
    apply Finset.sum_subset
    · intro k hk
      have hle := (Finset.mem_filter.mp hk).2
      exact Finset.mem_range.mpr (by omega)
    · intro k hk hnk
      have hk' := Finset.mem_range.mp hk
      have hgt : 2*J < k := by
        by_contra! he
        exact hnk (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩)
      exact Finset.sum_eq_zero fun t _ => by
        have hlt := lt_of_le_of_lt ((cm_shear_monomial_degree P t.val hd).trans
          (Nat.mul_le_mul_left _ (hs t.val t.property))) hgt
        rw [cmShearCoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← cm_shear_substitution_monomial S (fun t => (W t).layer c h) P,
      cm_shear_substitution_coeff]

end Q484.Signed
