import Q473Plus.Exact.ScaledOpen
import Q473.Limit.Rational

namespace Q473Plus.Exact
open Filter Topology Q473Plus.Lie
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℚ_[p] A] [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    [ContinuousSMul ℤ_[p] A]

theorem deepLattice (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (cb : Continuous fun z : A × A => B z.1 z.2)
    (P : Submodule ℤ_[p] A) (fg : P.FG) (op : (P : Set A) ∈ 𝓝 0)
    (U : Set A) (hu : U ∈ 𝓝 0) :
    ∃ M : Submodule ℤ_[p] A, M.FG ∧ (M : Set A) ∈ 𝓝 0 ∧ (M : Set A) ⊆ U ∧
      ∀ x ∈ M, ∀ y ∈ M, B x y ∈ scaled (p : ℤ_[p]) 12 M := by
  have tp : Tendsto (fun n : ℕ => (p : ℚ_[p])^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  have hc := Submodule.isCompact_of_fg fg
  have inside := Q473.Limit.eventually_pow_smul_subset_of_isCompact hc tp U hu
  have br := Q473.Limit.eventually_pow_smul_subset_of_isCompact
    ((hc.prod hc).image cb) tp _ (scaledOpen P op 12)
  obtain ⟨n,hn,hb⟩ := (inside.and br).exists
  refine ⟨scaled (p : ℤ_[p]) n P,fg.map _,scaledOpen P op n,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply hn
    refine ⟨x,hx,?_⟩
    change (p : ℚ_[p])^n • x = (p : ℤ_[p])^n • x
    rw [← IsScalarTower.algebraMap_smul ℚ_[p] ((p : ℤ_[p])^n) x,map_pow,map_natCast]
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have h : (p : ℤ_[p])^n • B x y ∈ scaled (p : ℤ_[p]) 12 P := by
      rw [← IsScalarTower.algebraMap_smul ℚ_[p] ((p : ℤ_[p])^n) (B x y),map_pow,map_natCast]
      exact hb ⟨B x y,⟨(x,y),⟨hx,hy⟩,rfl⟩,rfl⟩
    obtain ⟨z,hz,he⟩ := h
    change (p : ℤ_[p])^12 • z = (p : ℤ_[p])^n • B x y at he
    refine ⟨_,⟨z,hz,rfl⟩,?_⟩
    change (p : ℤ_[p])^12 • (p : ℤ_[p])^n • z =
      B ((p : ℤ_[p])^n • x) ((p : ℤ_[p])^n • y)
    rw [smul_comm,he,map_smul B,LinearMap.smul_apply,map_smul]

end Q473Plus.Exact
