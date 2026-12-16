import Q484.Quant.Loss

namespace Q484.Quant
open MvPolynomial

theorem integral_eval_bound {ι K : Type*} [Fintype ι] [NormedField K]
    [IsUltrametricDist K] (l : ι → K) (r : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ f : MvPolynomial ι K, f.totalDegree ≤ r →
      (∀ m, IsIntegral ℤ (f.coeff m)) → ‖eval l f‖ ≤ B := by
  classical
  let S := {m : ι →₀ ℕ | ∀ i, m i ≤ r}
  let encode : S → ι → Fin (r + 1) := fun m i =>
    ⟨m.val i, Nat.lt_succ_of_le (m.property i)⟩
  have hs : S.Finite := by
    apply Set.finite_coe_iff.mp
    apply Finite.of_injective encode
    intro a b h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  let term : (ι →₀ ℕ) → K := fun m => ∏ i, l i ^ m i
  refine ⟨1 + ∑ m ∈ hs.toFinset, ‖term m‖,
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _), ?_⟩
  intro f hd hc
  rw [MvPolynomial.eval_eq']
  refine (conjugate_eval_le f.support (fun m => f.coeff m) term
    (fun m _ => integral_norm_le_one (hc m))).trans ?_
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro m hm
  apply hs.mem_toFinset.mpr
  intro i
  exact (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree f i).trans hd)

end Q484.Quant
