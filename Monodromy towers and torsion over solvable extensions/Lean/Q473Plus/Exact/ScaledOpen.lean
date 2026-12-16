import Q473Plus.Lie.Nested

namespace Q473Plus.Exact
open Filter Topology Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]

theorem scaledOpen (U : Submodule ℤ_[p] V) (hu : (U : Set V) ∈ 𝓝 (0 : V)) (n : ℕ) :
    (scaled (p : ℤ_[p]) n U : Set V) ∈ 𝓝 (0 : V) := by
  let a := (p : ℚ_[p])^n
  have ha : a ≠ 0 := pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h : Tendsto (fun x : V => a⁻¹ • x) (𝓝 0) (𝓝 0) := by
    have ct : Continuous (fun x : V => a⁻¹ • x) := by fun_prop
    simpa only [smul_zero] using ct.tendsto (0 : V)
  filter_upwards [h.eventually hu] with x hx
  refine ⟨a⁻¹ • x,hx,?_⟩
  change (p : ℤ_[p])^n • (a⁻¹ • x) = x
  rw [← IsScalarTower.algebraMap_smul ℚ_[p] ((p : ℤ_[p])^n) (a⁻¹ • x),
    map_pow,map_natCast]
  exact smul_inv_smul₀ ha x

end Q473Plus.Exact
