import Q484.Stopping.MovingTests
import Q484.Stopping.PulledGraph
import Q484.Stopping.HitIndex
import Q484.Criterion.KernelIndex

namespace Q484.Stopping
open scoped Classical
open Q484.Criterion Finset

theorem complementEvent_index {G H : Type} [Group G] [AddCommGroup H] [Finite H]
    (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime]
    {V : ↥pool → Type} [∀ p, AddCommGroup (V p)] [∀ p, Module (ZMod p.val) (V p)]
    [∀ p, FiniteDimensional (ZMod p.val) (V p)]
    (W B : ∀ p : ↥pool, Submodule (ZMod p.val) (V p))
    (h : ∀ p, IsCompl (W p) (B p))
    (ρ : ∀ p, G →* (V p ≃ₗ[ZMod p.val] V p)) (r : ℕ) (g : G)
    (z : ∀ p, B p →ₗ[ZMod p.val] W p)
    (he : complementEvent W B h ρ r g z)
    (S T : AddSubgroup H) (red : ∀ p, H →+ V p)
    (hr : ∀ p, Function.Surjective (red p))
    (hS : ∀ p, ∀ v ∈ S, red p v ∈ (pulledGraph (h p) (z p)).map (ρ p g).toLinearMap)
    (hT : ∀ p, ∀ v ∈ T, red p v ∈ W p)
    (y : ℕ) (hy : 0 < y) (hp : ∀ p ∈ pool, y ≤ p) :
    y ^ r ≤ (S ⊔ T).index := by
  let t := univ.filter fun p : ↥pool => ∃ v : W p, v ≠ 0 ∧
    v.val ∈ (pulledGraph (h p) (z p)).map (ρ p g).toLinearMap
  let s := t.image Subtype.val
  have hs : ∀ l ∈ s, Nat.Prime l := by
    intro l hl
    obtain ⟨p,_,rfl⟩ := mem_image.mp hl
    exact (inferInstance : Fact p.val.Prime).out
  have hw : r ≤ s.card := by
    rw [show s.card = t.card from card_image_of_injective _ Subtype.val_injective]
    exact he
  have hprod : y ^ r ≤ ∏ l ∈ s, l := by
    refine (Nat.pow_le_pow_right hy hw).trans ?_
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod' 
    intro l hl
    obtain ⟨p,_,rfl⟩ := mem_image.mp hl
    exact hp _ p.property
  suffices (∏ l ∈ s, l) ^ (1 - 0 : ℕ) ≤ (S ⊔ T).index by simpa using hprod.trans (by simpa using this)
  apply kernel_index_bound S T s 1 0 hs
  intro l hl
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hl
  have hd := hit_finrank (W p) _ (ρ p g) (pulledGraph_complement (h p) (z p))
    (mem_filter.mp hp').2
  obtain ⟨f,hf,hk⟩ := local_kernel_projection (red p) (hr p) (S ⊔ T) ⊥
    ((pulledGraph (h p) (z p)).map (ρ p g).toLinearMap ⊔ W p) ⊥ 1 0
    (by
      intro v hv
      obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hv
      rw [map_add]
      exact Submodule.mem_sup.mpr ⟨_,hS p a ha,_,hT p b hb,rfl⟩)
    (by intro v hv; rw [AddSubgroup.mem_bot.mp hv, map_zero]; exact Submodule.zero_mem _)
    hd (by simp)
  exact ⟨f,hf,by simpa using hk⟩

end Q484.Stopping
