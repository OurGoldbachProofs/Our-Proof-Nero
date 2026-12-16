import Q473Plus.Exact.WeightUniform

namespace Q473Plus.Exact.Words
open scoped commutatorElement
variable {p n r : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem weightUniformMap
    (e : Matrix (Fin n) (Fin n) ℤ_[p] → (Matrix (Fin n) (Fin n) ℤ_[p])ˣ)
    (external : uniformMatrixTheorem p n e) (hn : 3 ≤ n) (odd : Odd n)
    (cop : Nat.Coprime r n) (hr : 30*n ≤ r)
    (j : (Matrix (Fin n) (Fin n) ℤ_[p])ˣ →* G) (cj : Continuous j) :
    ∃ B : ℕ → Subgroup G, (∀ h, IsCompact (B h : Set G)) ∧
      (∀ h, (B h : Set G) = (j ∘ e) '' (weightSL (p : ℤ_[p]) n (r*2^h) : Set _)) ∧
      (∀ h, (⁅B h,B h⁆ : Subgroup G).topologicalClosure = B (h+1)) ∧
      (∀ h, ⁅B h,B h⁆ ≤ B (h+1)) := by
  obtain ⟨U,hU,eq⟩ := weightUniform e external hn odd cop hr
  letI := hU
  let f := j.comp U.subtype
  have cf : Continuous f := cj.comp continuous_subtype_val
  let T := fun h => (Subgroup.derivedSeries U h).topologicalClosure
  let B := fun h => (T h).map f
  have c (h : ℕ) : IsCompact (B h : Set G) :=
    (Subgroup.isClosed_topologicalClosure _).isCompact.image cf
  have step (h : ℕ) : (⁅B h,B h⁆ : Subgroup G).topologicalClosure = B (h+1) := by
    change (⁅(T h).map f,(T h).map f⁆ : Subgroup G).topologicalClosure = (T (h+1)).map f
    rw [← Subgroup.map_commutator]
    have ht : T (h+1) = (⁅T h,T h⁆ : Subgroup U).topologicalClosure :=
      Q473.Limit.derived_closure_succ h
    rw [ht]
    apply SetLike.coe_injective
    have closed : IsClosedMap f := fun _ hs => (hs.isCompact.image cf).isClosed
    exact closed.closure_image_eq_of_continuous cf (⁅T h,T h⁆ : Subgroup U)
  refine ⟨B,c,?_,step,fun h => (Subgroup.le_topologicalClosure _).trans (step h).le⟩
  intro h
  change (j ∘ U.subtype) '' closure (Subgroup.derivedSeries U h : Set U) = _
  rw [Set.image_comp,eq,Set.image_comp]

end Q473Plus.Exact.Words
