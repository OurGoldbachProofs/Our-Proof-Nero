import Q484.Local.DiscExpansion
import Q484.Local.DiscIntegral

namespace Q484.Local

variable {n l : ℕ} {F : Type} [NormedField F]
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F)
    (v : Fin n → F) (P : (Fin l → ℕ) → F) (j : Fin l → ℕ)

theorem discGauss (ultra : ∀ a b : F, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (hx : ‖x‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    {M δ : ℝ} (hm : 0 ≤ M) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hP : ∀ k, ‖P k‖ * δ ^ (∑ i, k i) ≤ M) (a : Fin n → ℕ) :
    ‖discExpansion h x v P j a‖ * δ ^ (∑ i, a i) ≤ M / δ ^ (∑ i, j i) := by
  rw [le_div_iff₀ (by positivity), mul_assoc, mul_comm (δ ^ (∑ i, a i)), ← pow_add,
    ← le_div_iff₀ (by positivity)]
  let f := fun k : Fin l → ℕ => P k *
    (∏ i, discAtIdentity h x v i ^ k i).coeff (discIndex j a)
  suffices ∀ s : Finset (Fin l → ℕ), s ⊆ discIndices l ((∑ i, j i) + ∑ i, a i) →
      ‖∑ k ∈ s, f k‖ ≤ M / δ ^ ((∑ i, j i) + ∑ i, a i) from this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp only [Finset.sum_empty, norm_zero]; positivity
  | @insert k s hk ih =>
    intro sub
    rw [Finset.sum_insert hk]
    refine (ultra _ _).trans (max_le ?_ (ih ((Finset.subset_insert _ _).trans sub)))
    have hk' := (mem_discIndices _ _ k).mp (sub (Finset.mem_insert_self _ _))
    unfold f
    rw [le_div_iff₀ (by positivity), norm_mul]
    exact (mul_le_mul (mul_le_of_le_one_right (norm_nonneg _)
      (discIntegral h x v hx hv ultra k (discIndex j a)))
      (pow_le_pow_of_le_one hd.le hd' hk') (by positivity) (norm_nonneg _)).trans (hP k)

end Q484.Local
