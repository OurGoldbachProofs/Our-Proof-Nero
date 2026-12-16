import Q484.Local.DiscSubstitution

namespace Q484.Local
open MvPolynomial
open scoped Classical
noncomputable section

variable {F σ : Type} [NormedField F]

private theorem discSumUnit (ultra : ∀ a b : F, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {ι : Type} (s : Finset ι) (f : ι → F) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ultra _ _).trans (max_le (hf i) ih)

private def discRing (σ : Type) (ultra : ∀ a b : F, ‖a + b‖ ≤ max ‖a‖ ‖b‖) :
    Subring (MvPolynomial σ F) where
  carrier := {p | ∀ d, ‖p.coeff d‖ ≤ 1}
  zero_mem' := by intro d; simp
  one_mem' := by intro d; rw [coeff_one]; split <;> simp
  add_mem' := by
    intro p q hp hq d
    exact (ultra (p.coeff d) (q.coeff d)).trans (max_le (hp d) (hq d))
  neg_mem' := by
    intro p hp d
    change ‖-(p.coeff d)‖ ≤ 1
    rw [norm_neg]
    exact hp d
  mul_mem' := by
    intro p q hp hq d
    rw [MvPolynomial.coeff_mul]
    refine discSumUnit ultra _ _ fun i => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hq i.2)).trans (hp i.1)

theorem discIntegral {n l : ℕ}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F) (v : Fin n → F)
    (hx : ‖x‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    (ultra : ∀ a b : F, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (k : Fin l → ℕ) (d : (Fin l ⊕ Fin n) →₀ ℕ) :
    ‖(∏ i, discAtIdentity h x v i ^ k i).coeff d‖ ≤ 1 := by
  let S := discRing (Fin l ⊕ Fin n) ultra
  have hX (j : Fin l ⊕ Fin n) : X j ∈ S := by
    intro m
    rw [coeff_X]
    split <;> simp
  have hC {a : F} (ha : ‖a‖ ≤ 1) : C a ∈ S := by
    intro m
    rw [coeff_C]
    split
    · exact ha
    · simp
  have hi (i : Fin l) : discAtIdentity h x v i ∈ S := by
    obtain ⟨u,rfl⟩ := h.symm.surjective i
    rcases u with ⟨⟩ | ⟨_ | c,r⟩ <;> simp only [discAtIdentity, Equiv.apply_symm_apply]
    · exact hX _
    · exact S.add_mem (S.sub_mem (hX _) (S.mul_mem (hC (hv r)) (hX _)))
        (S.mul_mem (S.add_mem (hC hx) (hX _)) (hX _))
    · exact hX _
  have hp : (∏ i, discAtIdentity h x v i ^ k i) ∈ S :=
    S.prod_mem fun i _ => S.pow_mem (hi i) _
  exact hp d

end
end Q484.Local
