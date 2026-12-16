import Q473Plus.Cad.Ideal

open Filter Topology

namespace Q473Plus.Cad

variable {A G : Type*} [NormedRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Multiplication of curves realizes addition of tangent vectors.
Precomposition by a homothety realizes scalar multiplication. -/
def curveSpace (k : Type*) [NontriviallyNormedField k] [NormedAlgebra k A]
    (ρ : G →* Aˣ) (H : Subgroup G) : Submodule k A where
  carrier := {X | groupTangent k ρ H X}
  zero_mem' := by
    exact ⟨fun _ => 1, rfl, continuousAt_const, Eventually.of_forall (fun _ => H.one_mem),
      hasDerivAt_const _ _⟩
  add_mem' := by
    rintro X Y ⟨f, hf, cf, mf, df⟩ ⟨g, hg, cg, mg, dg⟩
    refine ⟨fun t => f t * g t, by simp [hf,hg], cf.mul cg,
      (mf.and mg).mono fun t h => H.mul_mem h.1 h.2, ?_⟩
    simpa [Pi.mul_def, hf, hg] using! df.mul dg
  smul_mem' := by
    rintro c X ⟨f, hf, cf, mf, df⟩
    have hc : HasDerivAt (fun t : k => c * t) c 0 := by
      simpa using (hasDerivAt_id' (0 : k)).const_mul c
    have hf' : ContinuousAt f (c * 0) := by simpa using cf
    have hm : ∀ᶠ t in 𝓝 (c * 0), f t ∈ H := by simpa using mf
    have hd : HasDerivAt (fun t => (ρ (f t) : A)) X (c * 0) := by simpa using df
    exact ⟨fun t => f (c * t), by simp [hf], hf'.comp hc.continuousAt,
      hc.continuousAt.eventually hm, hd.scomp 0 hc⟩

theorem closed_curve_space (k : Type*) [NontriviallyNormedField k] [CompleteSpace k]
    [NormedAlgebra k A] [FiniteDimensional k A] (ρ : G →* Aˣ) (H : Subgroup G) :
    ∃ N : Submodule k A, IsClosed (N : Set A) ∧ ∀ Y, Y ∈ N ↔ groupTangent k ρ H Y :=
  ⟨curveSpace k ρ H, (curveSpace k ρ H).isClosed_of_finiteDimensional, fun _ => Iff.rfl⟩

end Q473Plus.Cad
