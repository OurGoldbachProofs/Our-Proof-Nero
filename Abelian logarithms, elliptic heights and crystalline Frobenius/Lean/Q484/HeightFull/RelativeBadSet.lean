import Q484.HeightFull.BaseBadSet
import Q484.Division.Ramification

namespace Q484.Height
open NumberField

theorem exists_relative_bad_set (K F : Type) [Field K] [Field F]
    [NumberField K] [NumberField F] [Algebra K F] :
    ∃ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) ∧ Q484.Division.unramifiedOutside K F S := by
  obtain ⟨S, hp, he⟩ := exists_base_bad_set F
  refine ⟨S, hp, ?_⟩
  intro l hl hlS v hv hvp w hw hwv
  have : w.LiesOver (Ideal.span {(l : ℤ)}) := Ideal.LiesOver.trans w v _
  have : Algebra.IsEtaleAt ℤ w := he l hl hlS w
  have : Algebra.IsUnramifiedAt (𝓞 K) w := .of_restrictScalars ℤ w
  have hne : v ≠ ⊥ := by
    have hm : (l : ℤ) ∈ v.under ℤ := by
      rw [← hvp.over]
      exact Ideal.subset_span (Set.mem_singleton _)
    change algebraMap ℤ (𝓞 K) (l : ℤ) ∈ v at hm
    intro h
    rw [h, Ideal.mem_bot] at hm
    exact hl.ne_zero (by simpa using hm)
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v w hne]
  exact w.ramificationIdx_eq_one (𝓞 K)

end Q484.Height
