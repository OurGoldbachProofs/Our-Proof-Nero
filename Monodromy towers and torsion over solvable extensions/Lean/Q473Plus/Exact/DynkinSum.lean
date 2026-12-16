import Q473Plus.Exact.PadicWords
import Q473.Limit.Rational

namespace Q473Plus.Exact
open Filter Topology Q473Plus.Lie
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {A I : Type*} [NormedAddCommGroup A]
    [NormedSpace ℚ_[p] A] [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    [CompleteSpace A] [NonarchimedeanAddGroup A]

theorem dynkinSummable (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (P : Submodule ℤ_[p] A) (fg : P.FG)
    (power : ∀ x ∈ P, ∀ y ∈ P, B x y ∈ scaled (p : ℤ_[p]) 12 P)
    (f : I → A) (j : I → ℕ) (finite : ∀ n, (j ⁻¹' {n}).Finite)
    (terms : ∀ i, ∃ x ∈ P, ∃ y ∈ P, ∃ zs : List A, (∀ v ∈ zs, v ∈ P) ∧
      ∃ (m : List ℕ) (k d : ℕ), m.sum = j i ∧ zs.length + 2 = j i ∧ 0 < k ∧
        k ≤ j i ∧ 3 ≤ j i ∧ d = j i*k*(m.map Nat.factorial).prod ∧
        (d : ℤ_[p]) • f i = nested B x y zs) : Summable f := by
  have layerfg : (layer B P 1).FG := by
    have h := Submodule.FG.map₂ B fg fg
    rw [Submodule.map₂_eq_span_image2] at h
    exact h
  have mem (i : I) : f i ∈ scaled (p : ℤ_[p]) (j i) (layer B P 1) := by
    obtain ⟨x,hx,y,hy,zs,hz,m,k,d,hm,hlen,hk,hkj,hj,hd,ht⟩ := terms i
    have positive : 0 < (m.map Nat.factorial).prod := by
      clear hm hd
      induction m with
      | nil => simp
      | cons n m ih =>
        simp only [List.map_cons,List.prod_cons]
        exact Nat.mul_pos (Nat.factorial_pos n) ih
    obtain ⟨u,hu⟩ := padicFactor (p := p) d (by rw [hd]; positivity)
    simpa only [zero_add] using word_depth p B P jac power hx hy zs hz m hm hlen hk hkj hj hd
      u hu (smul_right_injective A (pow_ne_zero _ (NeZero.ne _))) (a := 0) (f i) (by simpa using ht)
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  have tj : Tendsto j cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Tendsto.cofinite_of_finite_preimage_singleton finite
  have tp : Tendsto (fun n : ℕ => (p : ℚ_[p])^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  intro U hU
  change ∀ᶠ i in cofinite, f i ∈ U
  have ev := Q473.Limit.eventually_pow_smul_subset_of_isCompact
    (Submodule.isCompact_of_fg layerfg) tp U hU
  filter_upwards [tj.eventually ev] with i hi
  obtain ⟨v,hv,he⟩ := mem i
  apply hi
  refine ⟨v,hv,?_⟩
  change (p : ℤ_[p])^(j i) • v = f i at he
  rw [← IsScalarTower.algebraMap_smul ℚ_[p] ((p : ℤ_[p])^(j i)) v,map_pow,map_natCast] at he
  exact he

end Q473Plus.Exact
