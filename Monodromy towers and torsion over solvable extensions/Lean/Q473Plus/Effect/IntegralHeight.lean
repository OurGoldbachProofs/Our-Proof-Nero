import Q473Plus.Effect.VeroneseExceptional
namespace Q473Plus.Effect
open Height AdmissibleAbsValues
variable {K : Type} [Field K] [AdmissibleAbsValues K]
    {I N : Type} [Finite I] [Nonempty I]

theorem integral_height (p : I → MvPolynomial N K) (B : ℕ) (hb : 1 ≤ B)
    (arch : ∀ v ∈ archAbsVal, ∀ i, (AddMonoidAlgebra.coeff (p i)).sum (fun _ c => v c) ≤ (B : ℝ))
    (fin : ∀ v : nonarchAbsVal, ∀ i, ∀ s ∈ (p i).support, v.val ((p i).coeff s) ≤ 1) :
    max (mulHeightBound p) 1 ≤ (B : ℝ) ^ totalWeight K := by
  have eq (v : nonarchAbsVal (K := K)) :
      (⨆ i, max (⨆ s : (p i).support, v.val ((p i).coeff s.val)) 1) = (1 : ℝ) := by
    have e (i : I) : max (⨆ s : (p i).support, v.val ((p i).coeff s.val)) 1 = (1 : ℝ) := by
      apply max_eq_right
      rcases isEmpty_or_nonempty (p i).support with h|h
      · simp
      exact ciSup_le fun s => fin v i s.val s.property
    simp_rw [e]
    simp
  refine max_le ?_ (one_le_pow₀ (by exact_mod_cast hb))
  rw [mulHeightBound_eq]
  simp_rw [eq]
  rw [finprod_one,mul_one]
  convert Multiset.prod_map_le_prod_map₀ _
    (fun _ : AbsoluteValue K ℝ => (B : ℝ))
    (fun v _ => Real.iSup_nonneg fun i => Finsupp.sum_nonneg fun _ _ => by positivity)
    (fun v hv => ciSup_le (arch v hv)) using 1
  simp [totalWeight,Multiset.map_const']
end Q473Plus.Effect
