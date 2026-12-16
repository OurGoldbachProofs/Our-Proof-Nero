import Q484.Rank.GeometricOrbit

namespace Q484.Rank
open Q484.Geometry

theorem conjugateFix_open {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup X] [DistribMulAction G X]
    (s : X →+ X) (hc : IsClosed {g : G | conjugateAdd g s = s})
    (hf : (Set.range (fun g : G => conjugateAdd g s)).Finite) :
    IsOpen {g : G | conjugateAdd g s = s} := by
  let F := Set.range (fun g : G => conjugateAdd g s) \ {s}
  have h : ∀ u ∈ F, IsClosed {g : G | conjugateAdd g s = u} := by
    rintro u ⟨⟨t, rfl⟩, _⟩
    have e : {g : G | conjugateAdd g s = conjugateAdd t s} =
        (fun g => t⁻¹ * g) ⁻¹' {g : G | conjugateAdd g s = s} := by
      ext g
      change conjugateAdd g s = conjugateAdd t s ↔ conjugateAdd (t⁻¹ * g) s = s
      constructor
      · intro hg
        rw [← conjugateAdd_mul, hg, conjugateAdd_mul, inv_mul_cancel, conjugateAdd_one]
      · intro hg
        simpa only [conjugateAdd_mul, mul_inv_cancel_left] using congrArg (conjugateAdd t) hg
    rw [e]
    exact hc.preimage (continuous_const.mul continuous_id)
  have he : {g : G | conjugateAdd g s = s}ᶜ =
      ⋃ u ∈ F, {g : G | conjugateAdd g s = u} := by
    ext g
    constructor
    · intro hg
      exact Set.mem_iUnion₂.mpr ⟨_, ⟨⟨g, rfl⟩, hg⟩, rfl⟩
    · intro hg
      obtain ⟨u, hu, hgu⟩ := Set.mem_iUnion₂.mp hg
      change conjugateAdd g s = u at hgu
      exact fun hh => hu.2 (hgu.symm.trans hh)
  rw [← isClosed_compl_iff, he]
  exact (hf.sdiff).isClosed_biUnion h

end Q484.Rank

