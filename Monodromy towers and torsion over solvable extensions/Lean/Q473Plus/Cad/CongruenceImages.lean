import Q473Plus.Cad.Isolation

open Set

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  {K : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]

theorem isolate_congruence_images {p : ℕ} [Fact p.Prime] (π : ∀ j, G →* K j)
    (hm : Antitone fun j => (π j).ker)
    (hf : ∀ j y, IsClosed {x | π j x = y})
    (hs : ∀ x : G, (∀ j, π j x = 1) → x = 1)
    (hg : ∀ i, 0 < i → ∃ S : Finset (π i).ker,
      Dense (Subgroup.closure (S : Set (π i).ker) : Set (π i).ker))
    (hp : ∀ i, 0 < i → ∀ j, IsPGroup p ((π j).comp (π i).ker.subtype).range)
    (H : Subgroup G) (hc : IsClosed (H : Set G)) (hn : H.index ≠ 0) :
    ∃ j, ∀ L : Subgroup G, IsClosed (L : Set G) → L.map (π j) = H.map (π j) → L = H := by
  haveI : H.FiniteIndex := ⟨hn⟩
  have ho (j) (y : K j) : IsOpen {x | π j x = y} := by
    have he : {x | π j x = y} = (⋃ a ∈ ({y} : Set (K j))ᶜ, {x | π j x = a})ᶜ := by
      ext x
      simp
      grind
    rw [he]
    exact ((Set.toFinite _).isClosed_biUnion (fun a _ => hf j a)).isOpen_compl
  have hk : ∀ j, IsClosed ((π j).ker : Set G) := fun j => hf j 1
  obtain ⟨i, hi, hiH⟩ := Q473.Limit.exists_pos_ker_subset π hm hk hs H
    (H.isOpen_of_isClosed_of_finiteIndex hc) H.one_mem
  obtain ⟨S, hS⟩ := hg i hi
  let U := (π i).ker
  let f := fun j => (π j).comp U.subtype
  refine open_isolated (p := p) π hm hk hs H U (ho i 1) hiH S hS
    (fun j => (f j).rangeRestrict) (hp i hi) (fun j => (f j).rangeRestrict_surjective)
    ?_ ?_ ?_ ?_
  · intro j y
    have he : {x | (f j).rangeRestrict x = y} =
        Subtype.val ⁻¹' {x | π j x = y.val} := by
      ext x
      exact Subtype.ext_iff
    rw [he]
    exact (ho j y.val).preimage continuous_subtype_val
  · intro a b hab x hx
    apply Subtype.ext
    exact hm hab (show (x : G) ∈ (π b).ker from congrArg Subtype.val hx)
  · intro j
    have he : ((f j).rangeRestrict.ker : Set U) = Subtype.val ⁻¹' ((π j).ker : Set G) := by
      ext x
      exact Subtype.ext_iff
    rw [he]
    exact (hk j).preimage continuous_subtype_val
  · intro x hx
    exact Subtype.ext (hs x fun j => congrArg Subtype.val (hx j))

end Q473Plus.Cad
