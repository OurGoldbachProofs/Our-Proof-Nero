import Q484.Tensor.ActualDegree

namespace Q484.Quant
open Q484.Tensor NumberField IsDedekindDomain Module

theorem disc_places (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [NumberField F]
    [hmax : (Ideal.span {(p : ℤ)}).IsMaximal]
    (hp : Ideal.span {(p : ℤ)} ≠ ⊥) (places : Finset (Ideal (𝓞 F)))
    (hover : ∀ v ∈ places, v.IsPrime ∧ v.LiesOver (Ideal.span {(p : ℤ)})) :
    places.card ≤ finrank ℚ F := by
  classical
  let P := Ideal.span {(p : ℤ)}
  have hsub : places ⊆ primesOverFinset P (𝓞 F) := by
    intro v hv
    exact (mem_primesOverFinset_iff hp (𝓞 F)).mpr (hover v hv)
  obtain ⟨al, _, hf, he⟩ := actual_completion_degrees p F hp
  letI := al
  letI := hf
  apply (Finset.card_le_card hsub).trans
  rw [← Ideal.sum_ramification_inertia (𝓞 F) ℚ F hp]
  calc
    _ = ∑ _v ∈ primesOverFinset P (𝓞 F), (1 : ℕ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v hv
      rw [← he ⟨v,hv⟩]
      exact Module.finrank_pos

end Q484.Quant
