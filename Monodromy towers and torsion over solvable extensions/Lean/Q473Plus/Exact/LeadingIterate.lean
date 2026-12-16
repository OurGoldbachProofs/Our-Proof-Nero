import Q473Plus.Exact.LeadingTower
namespace Q473Plus.Exact.Words
open Q473Plus.Surface Q473Plus.Lie
open scoped commutatorElement
variable {p n t d : ℕ} [Fact p.Prime] {I G V : Type*} [Fintype I] [DecidableEq I]
    [Group G] [AddCommGroup V] [Module ℤ_[p] V]
    {w : I → ℤ} {π : G →* (Matrix I I ℤ_[p])ˣ}
    {F : V →ₗ[ℤ_[p]] Matrix I I ℤ_[p]}

theorem leading_open [TopologicalSpace G] [IsTopologicalGroup G]
    (c : Continuous π) (hd : d ≤ t) (M : Submodule ℤ_[p] V) :
    IsOpen (leadingGroup π n w t d hd F M : Set G) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine Filter.mem_of_superset ((weightedErrorGroup_open π n w (t+d) c).mem_nhds
    (Subgroup.one_mem _)) ?_
  intro g hg
  exact ⟨0,M.zero_mem,weightedErrorGroup_anti (Nat.le_add_right t d) hg,
    by rw [map_zero,sub_zero]; exact hg.1⟩

theorem leading_iterate {M : Submodule ℤ_[p] V} {H : Subgroup G}
    (a : realizesLayer π n w t d F M H) (hd : d ≤ t)
    (B : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V)
    (br : ∀ x y, F (B x y) = F x * F y - F y * F x) (h : ℕ) :
    realizesLayer π n w (t*2^h) d F (layer B M h)
      ((Subgroup.derivedSeries H h).map H.subtype) := by
  induction h with
  | zero =>
    rw [pow_zero,mul_one,layer,Subgroup.derivedSeries_zero,Subgroup.map_top,Subgroup.range_subtype]
    exact a
  | succ h ih =>
    rw [pow_succ,← mul_assoc,mul_two,layer,Subgroup.derivedSeries_succ,Subgroup.map_commutator]
    exact ih.step (hd.trans (Nat.le_mul_of_pos_right _ (by positivity))) B br

theorem weighted_iterate {H : Subgroup G}
    {J : Matrix (Fin n) (Fin n) ℤ_[p] →ₗ[ℤ_[p]] Matrix I I ℤ_[p]}
    (a : realizesLayer π n w t d J (weightSL (p : ℤ_[p]) n t) H) (hd : d ≤ t)
    (hn : 3 ≤ n) (odd : Odd n) (cop : Nat.Coprime t n)
    (br : ∀ x y, J (x*y-y*x) = J x * J y - J y * J x) (h : ℕ) :
    realizesLayer π n w (t*2^h) d J (weightSL (p : ℤ_[p]) n (t*2^h))
      ((Subgroup.derivedSeries H h).map H.subtype) := by
  rw [← weight_layers _ t hn odd cop h]
  exact leading_iterate a hd (matrixBracket ℤ_[p] n) br h
end Q473Plus.Exact.Words
