import Q484.Smooth.SimplexMass

namespace Q484.PositiveSection
open Q484.Smooth MvPolynomial Finset
open scoped Classical

theorem movingColumn {I K V : Type} [Field K] [Fintype I] [Fintype V]
    (τ : K →+* ℂ) (P : I → MvPolynomial V K) (D : ℕ) {B : ℝ}
    (hb : 0 ≤ B)
    (h : ∀ a, ∑ i, ‖τ ((P i).coeff a)‖ ≤ B)
    (hz : ∀ a : V →₀ ℕ, ∀ j, D < a j → ∑ i, ‖τ ((P i).coeff a)‖ ≤ 0) :
    ∑ i, simplexMass (MvPolynomial.map τ (P i)) ≤ ((D:ℝ)+1)^Fintype.card V * B := by
  let S := univ.biUnion (fun i => (P i).support)
  have hbound (a : ↥S) (j : V) : a.val j ≤ D := by
    by_contra! hj
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp a.property
    have hh := single_le_sum (f := fun t => ‖τ ((P t).coeff a.val)‖)
      (fun _ _ => norm_nonneg _) (mem_univ i)
    have hn : τ ((P i).coeff a.val) ≠ 0 :=
      fun he => mem_support_iff.mp hi (τ.injective (he.trans (map_zero τ).symm))
    exact (norm_pos_iff.mpr hn).not_ge (hh.trans (hz a.val j hj))
  let encode : ↥S → V → Fin (D+1) := fun a j => ⟨a.val j, Nat.lt_succ_of_le (hbound a j)⟩
  have hinj : Function.Injective encode := by
    intro a b hab
    exact Subtype.ext (Finsupp.ext fun j => congrArg Fin.val (congrFun hab j))
  have hcard : S.card ≤ (D+1)^Fintype.card V := by
    simpa using Fintype.card_le_of_injective encode hinj
  have hi (i : I) : simplexMass (MvPolynomial.map τ (P i)) ≤ ∑ a ∈ S, ‖τ ((P i).coeff a)‖ := by
    unfold simplexMass
    rw [support_map_of_injective _ τ.injective]
    simp only [coeff_map]
    exact sum_le_sum_of_subset_of_nonneg
      (fun a ha => mem_biUnion.mpr ⟨i,mem_univ _,ha⟩) (fun _ _ _ => norm_nonneg _)
  refine (sum_le_sum (fun i _ => hi i)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun a _ => h a)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hb

#print axioms movingColumn
end Q484.PositiveSection
