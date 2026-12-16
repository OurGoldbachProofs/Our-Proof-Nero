import Q484.Rank.ComponentDescent

namespace Q484.Rank
open Q484.Geometry TopologicalSpace

variable {P Γ : Type*} [AddCommGroup P] [TopologicalSpace P]
  (tr : ∀ a : P, Continuous (fun y : P => a + y))
  (inv : Continuous (fun y : P => -y))

/-- Restriction to an invariant subgroup preserves its identity component.
This extends the descent argument for a fixed cyclic generator to kernels. -/
theorem componentIn_stable (H : AddSubgroup P) (σ : P ≃+ P)
    (hc : Continuous σ) (hs : ∀ y ∈ H, σ y ∈ H) :
    ∀ y ∈ componentIn H tr inv, σ y ∈ componentIn H tr inv := by
  let u : H → H := fun z => ⟨σ z, hs z z.property⟩
  have hu : Continuous u :=
    (hc.comp continuous_subtype_val).subtype_mk (fun z => hs z z.property)
  have hu0 : u 0 = 0 := Subtype.ext (map_zero σ)
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨u z, ?_, rfl⟩
  change u z ∈ connectedComponent (0 : H)
  simpa only [hu0] using hu.mapsTo_connectedComponent 0 hz

include tr inv in
/-- §11. The automorphisms may be indexed by an arbitrary family.
Only separate continuity of translations and continuity of negation enter. -/
theorem finite_ker_of_simple [NoetherianSpace P]
    (σ : Γ → P ≃+ P) (hc : ∀ g, Continuous (σ g))
    (simple : ∀ H : AddSubgroup P, IsClosed (H : Set P) →
      IsConnected (H : Set P) → (∀ g, ∀ y ∈ H, σ g y ∈ H) → H = ⊥ ∨ H = ⊤)
    (f : P →+ P) (hne : f ≠ 0) (hclosed : IsClosed (f.ker : Set P))
    (heq : ∀ g y, f (σ g y) = σ g (f y)) : Finite f.ker := by
  let H := f.ker
  let C := componentIn H tr inv
  let K := identityComponentSubgroup (subgroup_translate H tr) (subgroup_invert H inv)
  have hC : (C : Set P) = (Subtype.val : H → P) '' connectedComponent (0 : H) := rfl
  have hcl : IsClosed (C : Set P) := by
    rw [hC]
    exact hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hconn : IsConnected (C : Set P) := by
    rw [hC]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hs : ∀ g, ∀ y ∈ C, σ g y ∈ C := by
    intro g
    apply componentIn_stable tr inv H (σ g) (hc g)
    intro y hy
    change f y = 0 at hy
    change f (σ g y) = 0
    rw [heq, hy, map_zero]
  have hbot : C = ⊥ := by
    refine (simple C hcl hconn hs).resolve_right ?_
    intro htop
    apply hne
    ext y
    have hy : y ∈ C := by rw [htop]; exact AddSubgroup.mem_top y
    obtain ⟨z, _, rfl⟩ := hy
    exact z.property
  letI : NoetherianSpace H := Topology.IsInducing.noetherianSpace (i := H.subtype) ⟨rfl⟩
  letI : Finite (H ⧸ K) :=
    finite_identityComponent_quotient (subgroup_translate H tr) (subgroup_invert H inv)
  refine Finite.of_injective (QuotientAddGroup.mk' K) ?_
  intro a b hab
  have hmem : a - b ∈ K := QuotientAddGroup.eq_iff_sub_mem.mp hab
  have hz : H.subtype (a - b) ∈ C := ⟨a - b, hmem, rfl⟩
  rw [hbot, AddSubgroup.mem_bot] at hz
  exact sub_eq_zero.mp (show a - b = 0 from Subtype.ext hz)

end Q484.Rank
