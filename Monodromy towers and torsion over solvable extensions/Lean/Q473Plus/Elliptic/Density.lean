import Q473Plus.Elliptic.Coinvariants
import Q473Plus.Elliptic.Deep

noncomputable section
namespace Q473Plus.Elliptic
open Q473Plus.Exact Matrix
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]

theorem image_dense (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[p])) (h : ℕ)
    (ρ : G → Matrix (Fin 2) (Fin 2) ℚ_[p]) (D : Subgroup G)
    (ι : Subgroup.derivedSeries H h → G) (dense : closure (Set.range ι) = (D : Set G))
    (cont : Continuous (logCoordinates ∘ ρ))
    (closed : IsClosed (Submodule.span ℤ_[p]
      (Set.range ((logCoordinates ∘ ρ) ∘ ι)) : Set (Triple ℚ_[p])))
    (u : Subgroup.derivedSeries H h → (Fin 2 → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin 2 → ℤ_[p]))
    (factor : ∀ g w, evaluate w (logCoordinates (ρ (ι g))) =
      integralInclusion (integralTranspose H h g (u g w) - u g w)) :
    (integralCoinvariants H h).map integralInclusion = act (logs ρ D) := by
  rw [image_eq H h ((logCoordinates ∘ ρ) ∘ ι) u factor]
  apply congrArg act
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact Submodule.subset_span ⟨ι x,dense ▸
      (subset_closure (Set.mem_range_self x) : ι x ∈ closure (Set.range ι)),rfl⟩
  · unfold logs
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    have sub := closure_minimal
      (show Set.range ι ⊆ (logCoordinates ∘ ρ) ⁻¹'
        (Submodule.span ℤ_[p] (Set.range ((logCoordinates ∘ ρ) ∘ ι)) : Set (Triple ℚ_[p])) by
        rintro _ ⟨g,rfl⟩
        exact Submodule.subset_span ⟨g,rfl⟩) (closed.preimage cont)
    rw [dense] at sub
    exact sub hx

end Q473Plus.Elliptic
