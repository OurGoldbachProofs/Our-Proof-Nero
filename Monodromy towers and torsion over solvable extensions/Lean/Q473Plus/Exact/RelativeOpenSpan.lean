import Q473Plus.Exact.OpenSpan
import Q473Plus.Exact.ScaledOpen
namespace Q473Plus.Exact
open Filter Topology Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [FiniteDimensional ℚ_[p] V]

theorem relative_open_span (T : Set V) (k : ℕ) :
    ∀ᶠ x in 𝓝 (0 : V), x ∈ Submodule.span ℚ_[p] T →
      x ∈ scaled (p : ℤ_[p]) k (Submodule.span ℤ_[p] T) := by
  let S := Submodule.span ℚ_[p] T
  let L := (Submodule.span ℤ_[p] T).comap (S.subtype.restrictScalars ℤ_[p])
  have full : Submodule.span ℚ_[p] (L : Set S) = ⊤ := by
    let U := Submodule.span ℚ_[p] (L : Set S)
    have h : S ≤ U.map S.subtype := by
      apply Submodule.span_le.mpr
      intro x hx
      refine ⟨⟨x,Submodule.subset_span hx⟩,Submodule.subset_span ?_,rfl⟩
      exact Submodule.subset_span hx
    apply top_unique
    intro x _
    obtain ⟨y,hy,eq⟩ := h x.property
    exact (show y = x from Subtype.ext eq) ▸ hy
  have near := scaledOpen L ((open_of_span L full).mem_nhds (L.zero_mem)) k
  rw [nhds_subtype] at near
  obtain ⟨U,hu,sub⟩ := Filter.mem_comap.mp near
  filter_upwards [show U ∈ 𝓝 (0 : V) from hu] with x hx
  intro hs
  obtain ⟨y,hy,eq⟩ := sub (show (⟨x,hs⟩ : S) ∈ Subtype.val ⁻¹' U from hx)
  exact ⟨y.val,hy,congrArg Subtype.val eq⟩
end Q473Plus.Exact
