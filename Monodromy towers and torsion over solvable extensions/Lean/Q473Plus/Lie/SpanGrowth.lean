import Q473Plus.Lie.GroupGrowth
namespace Q473Plus.Lie.Grid.Model
open Matrix NormedSpace
variable {p d : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

theorem span_growth [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (theory : ∀ r, Decomposition r) (rank : Module.finrank ℤ_[p] M ≤ d^2)
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M)
    (ρ : M →ₗ[ℤ_[p]] Mat d p)
    (faithful : Function.Injective ρ)
    (comm : ∀ x y, ρ (A x y) = ρ x * ρ y - ρ y * ρ x)
    (v : Fin d → ℤ_[p]) {a n h k : ℕ} (hn : 2 ≤ n)
    (det : ¬ ∀ j, ∀ y ∈ layer A ⊤ (d^2),
      (p : ℤ_[p])^(a*(n+(2*d^2+12))) ∣ (ρ y *ᵥ v) j)
    {T : Type} [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    (ι : Mat d p →+* T) (rowMap : Fin d → T →L[ℚ_[p]] ℚ_[p])
    (coord : ∀ j b, rowMap j (ι b) = ((b *ᵥ v) j : ℚ_[p]))
    {G : Type} [Group G] (π : G →* (Mat d p)ˣ) (V : Subgroup G)
    (log : G → M)
    (span : layer A ⊤ h ≤ Submodule.span ℤ_[p] (log '' (V : Set G)))
    (small : ∀ g ∈ V, ι (ρ (log g)) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    (lift : ∀ g ∈ V, exp (ι (ρ (log g))) = ι (π g).val)
    (cong : ∀ g ∈ V, ∃ X, (π g).val - 1 = (p : ℤ_[p]) • X)
    (fixed : ∀ g ∈ V, ∀ j, (p : ℤ_[p])^k ∣ ((π g).val *ᵥ v - v) j) :
    k ≤ fastConstant theory d a * n * 2^h := by
  apply matrix_growth theory rank A ρ faithful comm v hn det
  intro j y hy
  have hle : Submodule.span ℤ_[p] (log '' (V : Set G)) ≤
      Submodule.comap (actionRow ρ v j) (Ideal.span {(p : ℤ_[p])^k}) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    change actionRow ρ v j (log g) ∈ Ideal.span {(p : ℤ_[p])^k}
    rw [Ideal.mem_span_singleton]
    choose w hw using fixed g hg
    exact log_fixed ι v j (rowMap j) (coord j) _ (small g hg) (π g).val (lift g hg)
      (cong g hg) k ⟨w,funext hw⟩ _ (coord j (ρ (log g)))
  exact Ideal.mem_span_singleton.mp (show actionRow ρ v j y ∈ Ideal.span {(p : ℤ_[p])^k}
    from hle (span hy))
end Q473Plus.Lie.Grid.Model
