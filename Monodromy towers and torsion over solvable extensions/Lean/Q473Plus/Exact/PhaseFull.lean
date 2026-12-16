import Q473Plus.Exact.UnscaleSpan
namespace Q473Plus.Exact
open Module Filter Topology
variable {p : ℕ} [Fact p.Prime] {A V R : Type*} [LieRing A] [LieAlgebra ℚ_[p] A]
    [LieAlgebra.IsSemisimple ℚ_[p] A] [Fintype (SimpleIndex ℚ_[p] A)]
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [Fintype R] [DecidableEq R]
    (E : A ≃ₗ[ℚ_[p]] V) (b : Basis R ℚ_[p] V)
local notation "Idx" => SimpleIndex ℚ_[p] A
theorem phase_full {W : Type*} [NormedRing W] [NormedAlgebra ℚ_[p] W]
    [Module ℤ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W] [FiniteDimensional ℚ_[p] W]
    (f : V →ₗ[ℚ_[p]] W) (inj : Function.Injective f) (X : ℕ → Set W)
    (small : ∀ U ∈ 𝓝 (0 : W), ∀ᶠ n in atTop, X n ⊆ U)
    (full : ∀ᶠ n in atTop, Submodule.span ℚ_[p] (X n) = LinearMap.range f)
    (d : ℕ → Idx → ℤ) (F : ℕ → Submodule ℤ_[p] V)
    (eq : ∀ᶠ n in atTop, Submodule.span ℤ_[p] (X n) =
      ((F n).map (depthScale E (d n))).map (f.restrictScalars ℤ_[p])) :
    ∀ᶠ n in atTop, (F n).FG ∧ Submodule.span ℚ_[p] (F n : Set V) = ⊤ := by
  obtain ⟨L,fg,op⟩ := standardLattice (p := p) (A := W)
  filter_upwards [small _ op, full, eq] with n hn hs he
  refine ⟨?_, unscale_span E f inj _ hs (d n) (F n) he⟩
  have fin : (Submodule.span ℤ_[p] (X n)).FG := fg.of_le (Submodule.span_le.mpr hn)
  rw [he] at fin
  exact Submodule.fg_of_fg_map_injective (depthScale E (d n)) (rational_bijective E (d n)).1
    (Submodule.fg_of_fg_map_injective (f.restrictScalars ℤ_[p]) inj fin)
end Q473Plus.Exact
