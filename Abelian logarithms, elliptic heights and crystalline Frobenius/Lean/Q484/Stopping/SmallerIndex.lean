import Q484.Stopping.PulledGraph
import Q484.Criterion.KernelIndex

namespace Q484.Stopping
open Module Q484.Criterion

/-- L1257–1260. The auxiliary space can lose dimension on reduction. -/
theorem smaller_index {G H : Type} [Group G] [AddCommGroup H] [Finite H]
    (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime]
    {V : ↥pool → Type} [∀ p, AddCommGroup (V p)] [∀ p, Module (ZMod p.val) (V p)]
    [∀ p, FiniteDimensional (ZMod p.val) (V p)]
    (W B : ∀ p : ↥pool, Submodule (ZMod p.val) (V p))
    (h : ∀ p, IsCompl (W p) (B p))
    (ρ : ∀ p, G →* (V p ≃ₗ[ZMod p.val] V p)) (g : G)
    (z : ∀ p, B p →ₗ[ZMod p.val] W p)
    (S T : AddSubgroup H) (red : ∀ p, H →+ V p)
    (hr : ∀ p, Function.Surjective (red p))
    (hS : ∀ p, ∀ v ∈ S, red p v ∈ (pulledGraph (h p) (z p)).map (ρ p g).toLinearMap)
    (W' : ∀ p : ↥pool, Submodule (ZMod p.val) (V p))
    (hT : ∀ p, ∀ v ∈ T, red p v ∈ W' p)
    (w d : ℕ) (hw : ∀ p, finrank (ZMod p.val) (W p) = w)
    (hd : ∀ p, finrank (ZMod p.val) (W' p) ≤ d) :
    (∏ l ∈ pool, l) ^ (w - d) ≤ (S ⊔ T).index := by
  apply kernel_index_bound S T pool w d
    (fun l hl => (inferInstance : Fact (⟨l, hl⟩ : ↥pool).val.Prime).out)
  intro l hl
  let p : ↥pool := ⟨l, hl⟩
  let C := pulledGraph (h p) (z p)
  have hc : IsCompl (W p) C := pulledGraph_complement (h p) (z p)
  refine local_kernel_projection (red p) (hr p) S T (C.map (ρ p g).toLinearMap)
    (W' p) w d (hS p) (hT p) ?_ (hd p)
  have he := Submodule.finrank_sup_add_finrank_inf_eq (W p) C
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, hw p] at he
  have hi := (C.equivMapOfInjective (ρ p g).toLinearMap (ρ p g).injective).finrank_eq
  have hq := (C.map (ρ p g).toLinearMap).finrank_quotient_add_finrank
  omega

end Q484.Stopping
