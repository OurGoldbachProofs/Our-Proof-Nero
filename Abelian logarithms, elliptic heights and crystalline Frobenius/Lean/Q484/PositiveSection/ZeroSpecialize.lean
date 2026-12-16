import Q484.Local.DiscSubstitution

namespace Q484.PositiveSection
open MvPolynomial Q484.Local
open scoped Classical
noncomputable section
variable {n : ℕ} {F : Type} [Field F]

def zeroSpecialize :
    MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F →ₐ[F] MvPolynomial (Fin n) F :=
  aeval (discParameter X)

def zeroSpecializeIndex (m : (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m (.inl i))

def zeroSpecializeGood (m : (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ) : Prop :=
  ∀ ij : Fin n × Fin n, ij.1 ≠ ij.2 → m (.inr ij) = 0

def zeroSpecializeKeep (m : (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ) (j : Fin n →₀ ℕ) : Prop :=
  zeroSpecializeGood m ∧ zeroSpecializeIndex m = j

@[simp] theorem zeroSpecializeIndex_apply (m : (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ)
    (i : Fin n) : zeroSpecializeIndex m i = m (.inl i) := by
  change Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm (fun i => m (.inl i))) i = _
  rw [Equiv.apply_symm_apply]

theorem zeroSpecialize_eval (p : MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F)
    (v : Fin n → F) : eval v (zeroSpecialize p) = eval (discParameter v) p := by
  have he : (aeval v).comp (zeroSpecialize (n := n) (F := F)) =
      aeval (discParameter v) := by
    apply MvPolynomial.algHom_ext
    rintro (i | ⟨i,j⟩) <;> simp [zeroSpecialize,discParameter,apply_ite]
  simpa only [AlgHom.comp_apply, aeval_eq_eval] using DFunLike.congr_fun he p

theorem zeroSpecialize_term (m : (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ) (c : F) :
    zeroSpecialize (monomial m c) =
      monomial (zeroSpecializeIndex m) (if zeroSpecializeGood m then c else 0) := by
  have hp : (∏ ij : Fin n × Fin n,
      (if ij.1 = ij.2 then (1 : MvPolynomial (Fin n) F) else 0) ^ m (.inr ij)) =
      if zeroSpecializeGood m then 1 else 0 := by
    split
    next hg =>
      apply Finset.prod_eq_one
      intro ij _
      by_cases h : ij.1 = ij.2
      · simp [h]
      · simp [h,hg ij h]
    next hg =>
      unfold zeroSpecializeGood at hg
      push Not at hg
      obtain ⟨ij,hi,hm⟩ := hg
      apply Finset.prod_eq_zero (Finset.mem_univ ij)
      simp [hi,zero_pow hm]
  have he := aeval_monomial (X : Fin n → MvPolynomial (Fin n) F)
    (zeroSpecializeIndex m) (if zeroSpecializeGood m then c else 0)
  rw [aeval_X_left, AlgHom.id_apply, Finsupp.prod_fintype _ _ (by simp)] at he
  rw [he,zeroSpecialize,aeval_monomial,Finsupp.prod_fintype _ _ (by simp),
    Fintype.prod_sum_type]
  simp only [discParameter,zeroSpecializeIndex_apply]
  rw [hp]
  split <;> simp

theorem zeroSpecialize_sum (p : MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F) :
    zeroSpecialize p = ∑ m ∈ p.support,
      monomial (zeroSpecializeIndex m) (if zeroSpecializeGood m then p.coeff m else 0) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => zeroSpecialize_term m _

theorem zeroSpecialize_coeff (p : MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F)
    (j : Fin n →₀ ℕ) :
    (zeroSpecialize p).coeff j =
      ∑ m ∈ p.support, if zeroSpecializeKeep m j then p.coeff m else 0 := by
  rw [zeroSpecialize_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : zeroSpecializeIndex m = j
  · simp [coeff_monomial,zeroSpecializeKeep,h]
  · simp [coeff_monomial,zeroSpecializeKeep,h,Ne.symm h]

theorem zeroSpecialize_degree (p : MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F) :
    (zeroSpecialize p).totalDegree ≤ p.totalDegree := by
  rw [zeroSpecialize_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hm))
  change (zeroSpecializeIndex m).sum (fun _ v => v) ≤ m.sum (fun _ v => v)
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype m _ (by simp),
    Fintype.sum_sum_type]
  simp

end
end Q484.PositiveSection
