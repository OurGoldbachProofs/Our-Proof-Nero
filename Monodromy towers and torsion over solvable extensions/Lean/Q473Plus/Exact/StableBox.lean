import Q473Plus.Exact.IntegralBox
import Q473.Limit.Rational
namespace Q473Plus.Exact
open Module Filter Topology Q473Plus.Lie
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V]

theorem stable_box (B : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V)
    (cb : Continuous fun z : V × V => B z.1 z.2)
    (Q P : Submodule ℤ_[p] V) (cq : IsCompact (Q : Set V)) (cp : IsCompact (P : Set V))
    (full : Submodule.span ℚ_[p] (Q : Set V) = ⊤) (op : (P : Set V) ∈ 𝓝 (0 : V)) :
    ∃ U : Submodule ℤ_[p] V, U ≤ Q ∧ Submodule.span ℚ_[p] (U : Set V) = ⊤ ∧
      ∀ x ∈ U, ∀ y ∈ P, B x y ∈ P := by
  have tp : Tendsto (fun n : ℕ => (p : ℚ_[p])^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  obtain ⟨k,hk⟩ := (Q473.Limit.eventually_pow_smul_subset_of_isCompact
    ((cq.prod cp).image cb) tp _ op).exists
  let U := scaled (p : ℤ_[p]) k Q
  refine ⟨U,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact Q.smul_mem _ hx
  · apply top_unique
    rw [← full]
    apply Submodule.span_le.mpr
    intro x hx
    have h : (p : ℚ_[p])^k • x ∈ U := by
      refine ⟨x,hx,?_⟩
      change (p : ℤ_[p])^k • x = _
      rw [← IsScalarTower.algebraMap_smul ℚ_[p] ((p : ℤ_[p])^k),map_pow,map_natCast]
    have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    simpa only [inv_smul_smul₀ (pow_ne_zero k hp)] using!
      (Submodule.span ℚ_[p] (U : Set V)).smul_mem ((p : ℚ_[p])^k)⁻¹ (Submodule.subset_span h)
  · rintro _ ⟨x,hx,rfl⟩ y hy
    change B ((p : ℤ_[p])^k • x) y ∈ P
    rw [map_smul,LinearMap.smul_apply,← IsScalarTower.algebraMap_smul ℚ_[p] ((p : ℤ_[p])^k),
      map_pow,map_natCast]
    exact hk ⟨B x y,⟨(x,y),⟨hx,hy⟩,rfl⟩,rfl⟩
end Q473Plus.Exact
