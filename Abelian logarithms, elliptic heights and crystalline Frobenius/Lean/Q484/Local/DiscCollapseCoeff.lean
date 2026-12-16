import Q484.Local.DiscCollapse
import Q484.Local.DiscIndices

namespace Q484.Local
open MvPolynomial
noncomputable section

variable {n l : ℕ} {F : Type} [CommRing F]

theorem discCollapse_term (v : Fin n → F) (j : Fin l → ℕ) (a : Fin n → ℕ) (c : F) :
    discCollapse v (monomial (discIndex j a) c) =
      monomial (Finsupp.equivFunOnFinite.symm j) (c * ∏ u, v u ^ a u) := by
  have hid : aeval (R := F) (X : Fin l → MvPolynomial (Fin l) F) =
      AlgHom.id F (MvPolynomial (Fin l) F) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X, AlgHom.id_apply]
  have he := aeval_monomial (X : Fin l → MvPolynomial (Fin l) F)
    (Finsupp.equivFunOnFinite.symm j) (c * ∏ u, v u ^ a u)
  rw [hid, AlgHom.id_apply, Finsupp.prod_fintype _ _ (by simp)] at he
  change aeval (R := F) (Sum.elim (X : Fin l → MvPolynomial (Fin l) F)
    (fun u => C (v u))) (monomial (discIndex j a) c) = _
  rw [he, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
  simp only [discIndex_apply, Sum.elim_inl, Sum.elim_inr]
  change C c * ((∏ i, X i ^ j i) * ∏ u, C (v u) ^ a u) =
    C (c * ∏ u, v u ^ a u) * ∏ i, X i ^ j i
  rw [map_mul, map_prod]
  simp only [map_pow]
  ring

theorem discCollapse_coeff_of_le (v : Fin n → F) (P : MvPolynomial (Fin l ⊕ Fin n) F)
    (j : Fin l → ℕ) (A : ℕ) (hA : P.totalDegree ≤ A) :
    (discCollapse v P).coeff (Finsupp.equivFunOnFinite.symm j) =
      ∑ a ∈ discIndices n A, P.coeff (discIndex j a) * ∏ u, v u ^ a u := by
  classical
  rw [P.as_sum]
  simp only [map_sum, MvPolynomial.coeff_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d hd
  let b := fun i : Fin l => d (.inl i)
  let a := fun u : Fin n => d (.inr u)
  have he : d = discIndex b a := by
    ext i
    cases i <;> simp [b,a]
  have hdeg : (discIndex b a).degree ≤ A := by
    rw [← he]
    exact (le_totalDegree hd).trans hA
  rw [discIndex_degree] at hdeg
  have ha : a ∈ discIndices n A := (mem_discIndices n A a).mpr (by omega)
  rw [Finset.sum_eq_single_of_mem a ha]
  · rw [he, discCollapse_term]
    by_cases hb : b = j
    · simp [hb, coeff_monomial]
    have hne : discIndex b a ≠ discIndex j a := by
      intro h
      apply hb
      funext i
      simpa using DFunLike.congr_fun h (Sum.inl i)
    have hne' : Finsupp.equivFunOnFinite.symm b ≠ Finsupp.equivFunOnFinite.symm j :=
      fun h => hb (Finsupp.equivFunOnFinite.symm.injective h)
    simp [coeff_monomial, hne, Ne.symm hne, hne', Ne.symm hne']
  · intro c _ hc
    have hne : d ≠ discIndex j c := by
      intro h
      apply hc
      funext u
      simpa [a] using (DFunLike.congr_fun h (Sum.inr u)).symm
    simp [coeff_monomial, hne, Ne.symm hne]

theorem discCollapse_coeff (v : Fin n → F) (P : MvPolynomial (Fin l ⊕ Fin n) F)
    (j : Fin l → ℕ) :
    (discCollapse v P).coeff (Finsupp.equivFunOnFinite.symm j) =
      ∑ a ∈ discIndices n P.totalDegree, P.coeff (discIndex j a) * ∏ u, v u ^ a u :=
  discCollapse_coeff_of_le v P j _ le_rfl

end
end Q484.Local
