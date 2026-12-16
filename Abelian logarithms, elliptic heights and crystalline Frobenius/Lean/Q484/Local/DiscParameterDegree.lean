import Q484.Local.DiscJet

namespace Q484.Local
open MvPolynomial
open scoped Classical

variable {F σ V : Type} [CommRing F]

private def parameterBound (p : MvPolynomial σ (MvPolynomial V F)) (b : ℕ) :=
  ∀ e, (p.coeff e).totalDegree ≤ b

variable {p q : MvPolynomial σ (MvPolynomial V F)} {a b : ℕ}

private theorem pbMul (hp : parameterBound p a) (hq : parameterBound q b) :
    parameterBound (p*q) (a+b) := by
  intro e
  rw [MvPolynomial.coeff_mul]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp i.1) (hq i.2)))

private theorem pbAdd (hp : parameterBound p a) (hq : parameterBound q b) :
    parameterBound (p+q) (max a b) := by
  intro e
  change (p.coeff e + q.coeff e).totalDegree ≤ max a b
  exact (totalDegree_add _ _).trans (max_le_max (hp e) (hq e))

private theorem pbSub (hp : parameterBound p a) (hq : parameterBound q b) :
    parameterBound (p-q) (max a b) := by
  intro e
  rw [coeff_sub]
  exact (totalDegree_sub _ _).trans (max_le_max (hp e) (hq e))

private theorem pbSum {ι : Type} {s : Finset ι} {f : ι → MvPolynomial σ (MvPolynomial V F)}
    (hf : ∀ i ∈ s, parameterBound (f i) a) : parameterBound (∑ i ∈ s, f i) a := by
  intro e
  rw [MvPolynomial.coeff_sum]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => hf i hi e)

private theorem pbX (i : σ) : parameterBound (F := F) (V := V) (X i) 0 := by
  intro e
  rw [coeff_X]
  split <;> simp

private theorem pbC {r : MvPolynomial V F} (hr : r.totalDegree ≤ a) :
    parameterBound (σ := σ) (C r) a := by
  intro e
  rw [coeff_C]
  split
  · exact hr
  · simp

private theorem paramX (i : V) : (X i : MvPolynomial V F).totalDegree ≤ 1 := by
  by_cases H : Nontrivial F
  · exact (totalDegree_X _).le
  · haveI := not_nontrivial_iff_subsingleton.mp H
    rw [Subsingleton.elim (X i : MvPolynomial V F) 0]
    simp

private theorem pbOne : parameterBound (σ := σ) (F := F) (V := V) 1 0 := by
  intro e
  rw [coeff_one]
  split <;> simp

private theorem pbPow (hp : parameterBound p 2) (m : ℕ) : parameterBound (p^m) (2*m) := by
  induction m with
  | zero => rw [pow_zero, mul_zero]; exact pbOne
  | succ m ih => rw [pow_succ, Nat.mul_succ]; exact pbMul ih hp

variable {n l : ℕ} (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F)

private theorem pbDisc (i : Fin l) : parameterBound (discSubstitution h x i) 2 := by
  obtain ⟨u,rfl⟩ := h.symm.surjective i
  rcases u with ⟨⟩ | ⟨_ | c,r⟩ <;> simp only [discSubstitution, Equiv.apply_symm_apply]
  · intro e
    exact (pbX (V := Fin n ⊕ (Fin n × Fin n)) (F := F)
      (Sum.inl (h.symm (.inl ())) : Fin l ⊕ Fin n) e).trans (Nat.zero_le _)
  · refine pbAdd (a := 2) (b := 0) ?_ ?_
    · refine pbSum fun j _ => ?_
      exact pbMul (pbC (paramX _))
        (pbSub (pbX _) (pbMul (pbC (paramX _)) (pbX _)))
    · exact pbMul (pbAdd (pbC (a := 0) (by simp)) (pbX _)) (pbX _)
  · refine pbSum fun j _ => ?_
    refine pbMul (a := 2) (b := 0) (pbC ?_) (pbX _)
    exact (paramX _).trans (by decide)

private theorem pbProduct (k : Fin l → ℕ) (s : Finset (Fin l)) :
    parameterBound (∏ i ∈ s, discSubstitution h x i ^ k i) (2 * ∑ i ∈ s, k i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, mul_zero]; exact pbOne
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_add]
    exact pbMul (pbPow (pbDisc h x i) _) ih

private theorem paramProd (a : Fin n → ℕ) (s : Finset (Fin n)) :
    (∏ u ∈ s, (X (Sum.inl u) : MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F) ^ a u).totalDegree ≤
      ∑ u ∈ s, a u := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ih)
    generalize a i = m
    induction m with
    | zero => simp
    | succ m hpow =>
      rw [pow_succ]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add hpow (paramX _))

theorem discParameterDegree (A J : ℕ) (P : (Fin l → ℕ) → F) (j : Fin l → ℕ) :
    (discJet h x A J P j).totalDegree ≤ 2*(A+J)+A := by
  unfold discJet
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add, discWeight]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (pbProduct h x k Finset.univ (discIndex j a)).trans
      (Nat.mul_le_mul_left _ ((mem_discIndices _ _ _).mp hk))
  · exact (paramProd (F := F) a Finset.univ).trans ((mem_discIndices _ _ _).mp ha)

end Q484.Local

