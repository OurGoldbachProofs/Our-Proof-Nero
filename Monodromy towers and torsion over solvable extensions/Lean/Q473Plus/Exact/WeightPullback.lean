import Mathlib
namespace Q473Plus.Exact.Words
open scoped commutatorElement
variable {G H V : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]

theorem pullback_layers (f : G →* H) (emb : Topology.IsEmbedding f)
    (e : V → G) (M : ℕ → Set V) (U : ℕ → Subgroup H)
    (comp : ∀ h, IsCompact (U h : Set H))
    (image : ∀ h, (U h : Set H) = (f ∘ e) '' M h)
    (step : ∀ h, (⁅U h,U h⁆ : Subgroup H).topologicalClosure = U (h+1)) :
    ∃ B : ℕ → Subgroup G, (∀ h, IsCompact (B h : Set G)) ∧
      (∀ h, (B h : Set G) = e '' M h) ∧
      (∀ h, (⁅B h,B h⁆ : Subgroup G).topologicalClosure = B (h+1)) := by
  let B := fun h => (U h).comap f
  have im (h : ℕ) : (B h : Set G) = e '' M h := by
    change f ⁻¹' (U h : Set H) = _
    rw [image,Set.image_comp,Set.preimage_image_eq _ emb.injective]
  have map (h : ℕ) : (B h).map f = U h := by
    apply SetLike.coe_injective
    change f '' (B h : Set G) = _
    rw [im,image,Set.image_comp]
  refine ⟨B,fun h => emb.isCompact_iff.mpr ?_,im,?_⟩
  · change IsCompact (((B h).map f : Subgroup H) : Set H)
    rw [map]
    exact comp h
  intro h
  apply SetLike.coe_injective
  change closure ((⁅B h,B h⁆ : Subgroup G) : Set G) = f ⁻¹' (U (h+1) : Set H)
  rw [emb.closure_eq_preimage_closure_image,← step]
  change f ⁻¹' closure (((⁅B h,B h⁆ : Subgroup G).map f : Subgroup H) : Set H) = _
  rw [Subgroup.map_commutator,map]
  rfl

theorem forward_layers [T2Space H] (j : G →* H) (cj : Continuous j)
    (e : V → G) (M : ℕ → Set V) (B : ℕ → Subgroup G)
    (comp : ∀ h, IsCompact (B h : Set G))
    (image : ∀ h, (B h : Set G) = e '' M h)
    (step : ∀ h, (⁅B h,B h⁆ : Subgroup G).topologicalClosure = B (h+1)) :
    ∃ U : ℕ → Subgroup H, (∀ h, IsCompact (U h : Set H)) ∧
      (∀ h, (U h : Set H) = (j ∘ e) '' M h) ∧
      (∀ h, (⁅U h,U h⁆ : Subgroup H).topologicalClosure = U (h+1)) ∧
      (∀ h, ⁅U h,U h⁆ ≤ U (h+1)) := by
  let U := fun h => (B h).map j
  have c (h : ℕ) : IsCompact (U h : Set H) := (comp h).image cj
  have s (h : ℕ) : (⁅U h,U h⁆ : Subgroup H).topologicalClosure = U (h+1) := by
    unfold U
    rw [← Subgroup.map_commutator]
    apply le_antisymm
    · apply Subgroup.topologicalClosure_minimal _ _ (c (h+1)).isClosed
      exact Subgroup.map_mono ((Subgroup.le_topologicalClosure _).trans (step h).le)
    rw [← step]
    exact image_closure_subset_closure_image cj
  refine ⟨U,c,?_,s,fun h => (Subgroup.le_topologicalClosure _).trans (s h).le⟩
  intro h
  change j '' (B h : Set G) = _
  rw [image,Set.image_comp]
end Q473Plus.Exact.Words
