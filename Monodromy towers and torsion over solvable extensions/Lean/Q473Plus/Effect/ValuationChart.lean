import Mathlib
namespace Q473Plus.Effect.Atlas
variable {K ι : Type*} [Field K] [Fintype ι]

theorem projective_center (O : ValuationSubring K) (x : ι → K)
    (hx : ∃ i, x i ≠ 0) :
    ∃ i, x i ≠ 0 ∧ ∀ j, x j / x i ∈ O := by
  obtain ⟨l,hl⟩ := hx
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => O.valuation (x j))
    ⟨l,Finset.mem_univ l⟩
  have h (j : ι) := (O.valuation_le_iff (x j) (x i)).mp (hi j (Finset.mem_univ j))
  have ne : x i ≠ 0 := by
    obtain ⟨a,ha⟩ := h l
    intro eq
    rw [eq,mul_zero] at ha
    exact hl ha.symm
  refine ⟨i,ne,fun j => ?_⟩
  obtain ⟨a,ha⟩ := h j
  rw [(div_eq_iff ne).mpr ha.symm]
  exact a.property

theorem unit_in_cover (O : ValuationSubring K) (u v : ι → O)
    (cover : ∑ i, u i * v i = 1) : ∃ i, IsUnit (v i) := by
  by_contra! h
  have bad : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [← cover]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
      (show v i ∈ IsLocalRing.maximalIdeal O from h i)
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top
    ((IsLocalRing.maximalIdeal O).eq_top_of_isUnit_mem bad isUnit_one)

end Q473Plus.Effect.Atlas


