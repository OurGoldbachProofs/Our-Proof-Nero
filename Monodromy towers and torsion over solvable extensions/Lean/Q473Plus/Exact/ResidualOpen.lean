import Q473Plus.Exact.FullDifference
import Q473Plus.Exact.OpenSpan
namespace Q473Plus.Exact
open Module
variable {p : ℕ} [Fact p.Prime] {V G : Type*} [Group G]
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [FiniteDimensional ℚ_[p] V]

theorem residual_open (ρ : G →* Module.End ℚ_[p] V) (H : Subgroup G) [H.Normal]
    (a : G → Module.End ℤ_[p] V) (same : ∀ g x, a g x = ρ g x)
    (L : Submodule ℤ_[p] V) (full : Submodule.span ℚ_[p] (L : Set V) = ⊤)
    (P : Module.End ℤ_[p] V) (fixed : ∀ x, (∀ g ∈ H, ρ g x = x) → P x = x)
    {I : Type*} (W : I → Submodule ℚ_[p] V) (simple : ∀ i, simpleUnder ρ ⊤ (W i))
    (cover : ⨆ i, W i = ⊤) :
    IsOpen ((differencesOn a L H ⊔ LinearMap.range P : Submodule ℤ_[p] V) : Set V) := by
  let M := differencesOn a L H ⊔ LinearMap.range P
  let U := Submodule.span ℚ_[p] (M : Set V)
  have dif (g : G) (hg : g ∈ H) (x : V) : ρ g x - x ∈ U := by
    have h : (L : Set V) ⊆ (U.comap (ρ g - LinearMap.id) : Set V) := by
      intro y hy
      change ρ g y - y ∈ U
      rw [← same]
      exact Submodule.subset_span (show a g y - y ∈ M from
        (show differencesOn a L H ≤ M from le_sup_left) ((differencesOn_le a L _ H).mp le_rfl g hg y hy))
    exact (Submodule.span_le.mpr h) (show x ∈ Submodule.span ℚ_[p] (L : Set V) by rw [full]; trivial)
  apply open_of_span
  change U = ⊤
  apply top_unique
  rw [← cover,iSup_le_iff]
  intro i
  by_cases h : ∃ g ∈ H, ∃ x ∈ W i, ρ g x ≠ x
  · rw [← differenceSimpleFull ρ H _ (simple i) h]
    exact (differencesOn_le ρ _ U H).mpr (fun g hg x _ => dif g hg x)
  · intro x hx
    have eq := fixed x (fun g hg => by
      by_contra ne
      exact h ⟨g,hg,x,hx,ne⟩)
    exact Submodule.subset_span (show x ∈ M from
      (show LinearMap.range P ≤ M from le_sup_right) ⟨x,eq⟩)
end Q473Plus.Exact
