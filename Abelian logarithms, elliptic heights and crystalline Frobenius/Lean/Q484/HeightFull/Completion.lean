import Q484.HeightFull.TorsionLevel

namespace Q484.Height

variable {p : ℕ} [Fact p.Prime]
  {X T Y : Type*} [AddCommGroup X] [AddCommGroup T] [AddCommGroup Y]
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]

/-- Transfer a finite-index logarithm chart through the p-completion
map from a compact group. Finite quotient projections suffice to
detect every p-primary torsion point. -/
theorem local_completion_chart
    (H : AddSubgroup X) (finite : H.index ≠ 0)
    (log : X →+ ℚ_[p]) (chart : Set.InjOn log H)
    (j : T →+ X) (hj : Function.Injective j) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0)
    (ι : X →+ Y) (cont : Continuous ι) (dense : DenseRange ι)
    (projection : ∀ n : ℕ, ∃ r : Y →+ X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range,
      ∀ x, r (ι x) = QuotientAddGroup.mk x)
    (completed : Y →+ ℚ_[p]) (comm : ∀ x, completed (ι x) = log x) :
    (H.map ι).index ≠ 0 ∧ Set.InjOn completed (H.map ι) ∧
      Function.Injective (fun t => ι (j t)) := by
  have surj : Function.Surjective ι := by
    intro y
    have h := dense y
    rw [(isCompact_range cont).isClosed.closure_eq] at h
    exact h
  refine ⟨?_, ?_, completed_torsion_injective H finite log chart j hj primary ι ?_⟩
  · exact Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (H.index_map_dvd surj) (Nat.pos_of_ne_zero finite))
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    rw [comm, comm] at eq
    exact congrArg ι (chart hx hy eq)
  · intro x hx n
    obtain ⟨r,hr⟩ := projection n
    have hz := hr x
    rw [hx, map_zero, eq_comm, QuotientAddGroup.eq_zero_iff] at hz
    exact hz

end Q484.Height
