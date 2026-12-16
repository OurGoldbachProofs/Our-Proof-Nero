import Q484.Signed.CyclotomicAwayPrimary
import Q484.Signed.CyclotomicAwayDiv
import Q484.Signed.CyclotomicBound

namespace Q484.Signed
variable {D L : Type*} [Group D] [AddCommGroup L] [DistribMulAction D L]
    [TopologicalSpace D] [CompactSpace D] [TopologicalSpace L] [DiscreteTopology L]

/-- The finite local field may depend on the fixed point. This applies to
an infinite algebraic layer by taking a field of definition for that point. -/
theorem cyclotomic_away_local (p : ℕ) (b : D → galoisPrimary p L) (cont : Continuous b)
    (localField : ∀ x : L, (∀ g : D, g • x = x) → ∃ M : AddSubgroup L, x ∈ M ∧
      (∀ y : M, ∀ g : D, g • y.val = y.val) ∧ ∃ H : AddSubgroup M,
        Finite (M ⧸ H) ∧ Function.Surjective (fun z : H => p • z)) :
    (∃ x : L, ∀ g : D, (b g).val = g • x - x) ↔
    ∃ z : galoisPrimary p L, ∀ g : D, (b g).val = g • z.val - z.val := by
  obtain ⟨n,hn⟩ := cyclotomic_bound p (fun g => (b g).val)
    (continuous_subtype_val.comp cont) (fun g => (b g).property)
  apply cyclotomic_away_primary p _ n hn
  intro x hx
  obtain ⟨M,hm,hfix,H,hfin,hp⟩ := localField x hx
  letI := hfin
  obtain ⟨y,k,hk⟩ := cyclotomic_away_div p H hp ⟨x,hm⟩ n
  exact ⟨y.val,hfix y,k,congrArg Subtype.val hk⟩

end Q484.Signed
