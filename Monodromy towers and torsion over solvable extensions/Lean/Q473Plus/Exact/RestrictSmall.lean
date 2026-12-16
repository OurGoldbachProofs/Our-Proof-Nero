import Q473Plus.Exact.RestrictSpan
import Q473Plus.Exact.StandardLattice
namespace Q473Plus.Exact
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℚ_[p] V]
    [NormedSpace ℚ_[p] W] [Module ℤ_[p] V] [Module ℤ_[p] W]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] W]
    [FiniteDimensional ℚ_[p] V] [ContinuousSMul ℤ_[p] V] [IsUltrametricDist W]

theorem restrict_small (f : V →ₗ[ℚ_[p]] W) (emb : IsEmbedding f)
    (X : ℕ → Set W) (small : ∀ U ∈ 𝓝 (0 : W), ∀ᶠ n in atTop, X n ⊆ U) :
    let L := fun n => (Submodule.span ℤ_[p] (X n)).comap (f.restrictScalars ℤ_[p])
    (∀ U ∈ 𝓝 (0 : V), ∀ᶠ n in atTop, (L n : Set V) ⊆ U) ∧
    ∀ᶠ n in atTop, IsCompact (L n : Set V) := by
  intro L
  have shrink (U : Set V) (hu : U ∈ 𝓝 0) : ∀ᶠ n in atTop, (L n : Set V) ⊆ U := by
    rw [emb.nhds_eq_comap,map_zero] at hu
    obtain ⟨T,ht,sub⟩ := Filter.mem_comap.mp hu
    obtain ⟨r,pos,ball⟩ := Metric.mem_nhds_iff.mp ht
    filter_upwards [small _ (Metric.ball_mem_nhds _ pos)] with n hn
    intro x hx
    apply sub
    apply ball
    change f x ∈ Submodule.span ℤ_[p] (X n) at hx
    change f x ∈ Metric.ball (0 : W) r
    simp only [Metric.mem_ball,dist_zero_right]
    generalize f x = y at hx ⊢
    induction hx using Submodule.span_induction with
    | mem y hy => simpa using hn hy
    | zero => simpa using pos
    | add a b _ _ ha hb => exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)
    | smul c a _ ha =>
      rw [← IsScalarTower.algebraMap_smul ℚ_[p] c a,norm_smul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) c.property) ha
  refine ⟨shrink,?_⟩
  obtain ⟨P,fg,op⟩ := standardLattice (p := p) (A := V)
  filter_upwards [shrink _ op] with n h
  exact Submodule.isCompact_of_fg (fg.of_le (show L n ≤ P from h))
end Q473Plus.Exact
