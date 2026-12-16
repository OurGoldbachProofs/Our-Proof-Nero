import Mathlib

namespace Q473Plus.Exact
open Topology
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [TopologicalSpace V] [IsTopologicalAddGroup V]

theorem compactStates (F : ℕ → Submodule R V) (C : Set V) (hc : IsCompact C)
    (upper : ∀ n, (F n : Set V) ⊆ C) (U : Set V) (hu : U ∈ 𝓝 (0 : V))
    (lower : ∀ n, U ⊆ (F n : Set V)) : Finite (Set.range F) := by
  classical
  obtain ⟨W,sub,op,zero⟩ := mem_nhds_iff.mp hu
  let B := fun x : V => {y | y-x ∈ W}
  have opened (x : V) : IsOpen (B x) := op.preimage (continuous_id.sub continuous_const)
  have cover : C ⊆ ⋃ x, B x := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,by change x-x ∈ W; rwa [sub_self]⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover B opened cover
  let code : Set.range F → Set (↥s) := fun M => {x | x.val ∈ M.val}
  have detect (n : ℕ) (y : V) (x : ↥s) (h : y ∈ B x.val) :
      y ∈ F n ↔ x.val ∈ F n := by
    have t : y-x.val ∈ F n := lower n (sub h)
    constructor
    · intro hy
      simpa only [sub_sub_cancel] using (F n).sub_mem hy t
    · intro hx
      simpa only [sub_add_cancel] using (F n).add_mem t hx
  apply Finite.of_injective code
  rintro ⟨_,⟨n,rfl⟩⟩ ⟨_,⟨m,rfl⟩⟩ eq
  apply Subtype.ext
  change F n = F m
  ext y
  by_cases h : y ∈ C
  · obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hs h)
    obtain ⟨mem,hb⟩ := Set.mem_iUnion.mp hx
    let t : ↥s := ⟨x,mem⟩
    rw [detect n y t hb,detect m y t hb]
    exact Set.ext_iff.mp eq t
  · exact iff_of_false (fun hy => h (upper n hy)) (fun hy => h (upper m hy))

end Q473Plus.Exact
