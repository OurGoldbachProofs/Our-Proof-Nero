import Q473Plus.Exact.WeightUniformMap

namespace Q473Plus.Exact.Words
open scoped commutatorElement
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem blockInside (B : ℕ → Subgroup G)
    (step : ∀ h, (⁅B h,B h⁆ : Subgroup G).topologicalClosure = B (h+1))
    (U : Subgroup G) (sub : B 0 ≤ U) (h : ℕ) :
    B h ≤ ((Subgroup.derivedSeries U h).map U.subtype).topologicalClosure := by
  induction h with
  | zero =>
    rw [Subgroup.derivedSeries_zero,Subgroup.map_top,Subgroup.range_subtype]
    exact sub.trans U.le_topologicalClosure
  | succ h ih =>
    rw [← step,Subgroup.derivedSeries_succ,Subgroup.map_commutator,
      ← Q473.Limit.closed_commutator_eq ((Subgroup.derivedSeries U h).map U.subtype)
        ((Subgroup.derivedSeries U h).map U.subtype)]
    exact Subgroup.topologicalClosure_mono (Subgroup.commutator_mono ih ih)

theorem weightUniformInside {p n r : ℕ} [Fact p.Prime]
    (B : ℕ → Subgroup G)
    (step : ∀ h, (⁅B h,B h⁆ : Subgroup G).topologicalClosure = B (h+1))
    (U : Subgroup G) (sub : B 0 ≤ U)
    (expBlock : Matrix (Fin n) (Fin n) ℤ_[p] → G)
    (image : ∀ h, (B h : Set G) = expBlock '' (weightSL (p : ℤ_[p]) n (r*2^h) : Set _))
    {T : Type*} [TopologicalSpace T] (π : G → T) (cont : Continuous π)
    (h : ℕ) (Z : Matrix (Fin n) (Fin n) ℤ_[p]) (hz : Z ∈ weightSL (p : ℤ_[p]) n (r*2^h)) :
    π (expBlock Z) ∈ closure ((fun u : U => π u.val) '' (Subgroup.derivedSeries U h : Set U)) := by
  have mem : expBlock Z ∈ B h := by
    change expBlock Z ∈ (B h : Set G)
    rw [image]
    exact ⟨Z,hz,rfl⟩
  change π (expBlock Z) ∈ closure ((π ∘ U.subtype) '' _)
  rw [Set.image_comp]
  exact image_closure_subset_closure_image cont ⟨_,blockInside B step U sub h mem,rfl⟩

end Q473Plus.Exact.Words
