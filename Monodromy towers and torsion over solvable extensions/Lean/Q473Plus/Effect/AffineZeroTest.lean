import Q473Plus.Effect.AffineSeparation
namespace Q473Plus.Effect
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {n : ℕ}

theorem affine_zero_test (w : Fin n → R) :
    (¬ ∃ f : R →ₐ[K] Ω, ∀ j, f (w j) = 0) ↔ Ideal.span (Set.range w) = ⊤ := by
  constructor
  · intro h
    by_contra ne
    obtain ⟨I,hm,le⟩ := Ideal.exists_le_maximal _ ne
    obtain ⟨f,hf⟩ := affine_point (K := K) Ω I
    apply h
    refine ⟨f,fun j => ?_⟩
    have e := le (Ideal.subset_span (Set.mem_range_self (f := w) j))
    rw [← hf] at e
    exact RingHom.mem_ker.mp e
  · rintro h ⟨f,hf⟩
    have le : Ideal.span (Set.range w) ≤ RingHom.ker f.toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact RingHom.mem_ker.mpr (hf j)
    rw [h] at le
    exact one_ne_zero ((map_one f).symm.trans (RingHom.mem_ker.mp (le (Submodule.mem_top))))
end Q473Plus.Effect
