import Q473Plus.Effect.SectionGraph
namespace Q473Plus.Effect
variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [Field S] [Algebra K S]
    {m : ℕ}

def genericCoordinates [DecidableEq S] [Encodable K] (g : R →ₐ[K] S)
    (F : (Fin m → K) →ₗ[K] R) (inj : Function.Injective (g.toLinearMap.comp F))
    (u : R) (hu : u ∈ LinearMap.range F) :
    {v : Fin m → K // F v = u} := by
  have mem : g u ∈ LinearMap.range (g.toLinearMap.comp F) := by
    obtain ⟨v,rfl⟩ := hu
    exact ⟨v,rfl⟩
  let hit := sectionCoordinates _ _ mem
  refine ⟨hit.val,?_⟩
  obtain ⟨v,hv⟩ := hu
  exact (congrArg F (inj (hit.property.trans (congrArg g hv.symm)))).trans hv

theorem graph_injective {J X Ω : Type} [Field Ω] [Algebra K Ω]
    (A : J → Subalgebra K S) (h t : J → Sˣ)
    (i : X → J) (ev : ∀ x, A (i x) →ₐ[K] Ω) (d : ℤ × ℤ) :
    Set.InjOn (AlgHom.fst K S (X → Ω)) (graphSpace A h t i ev d) := by
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ e
  exact congrArg (chartGraph A h t i ev d) (Subtype.ext e)

theorem graph_one {J X Ω : Type} [Field Ω] [Algebra K Ω]
    (A : J → Subalgebra K S) (h t : J → Sˣ)
    (i : X → J) (ev : ∀ x, A (i x) →ₐ[K] Ω) :
    (1 : S × (X → Ω)) ∈ graphSpace A h t i ev (0,0) := by
  refine ⟨⟨1,chart_one A h t⟩,?_⟩
  apply Prod.ext
  · rfl
  funext x
  change ev x _ = 1
  rw [← map_one (ev x)]
  apply congrArg (ev x)
  apply Subtype.ext
  change (1 : S) * chartFactor h t (0,0) (i x) = 1
  simp [chartFactor]
end Q473Plus.Effect
