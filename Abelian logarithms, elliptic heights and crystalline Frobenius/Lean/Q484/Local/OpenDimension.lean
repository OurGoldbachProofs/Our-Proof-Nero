import Mathlib

open Order TopologicalSpace Topology
namespace Q484.Local

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

theorem openEmbeddingDimension {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    (f : ∀ i, Y i → X) (ho : ∀ i, IsOpenEmbedding (f i))
    (hc : ∀ x : X, ∃ i, x ∈ Set.range (f i)) {d : WithBot ℕ∞}
    (hd : ∀ i, topologicalKrullDim (Y i) ≤ d) : topologicalKrullDim X ≤ d := by
  rw [topologicalKrullDim, krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
  obtain ⟨i, y, hy⟩ := hc x
  have hZ : (f i ⁻¹' (Z : Set X)).Nonempty :=
    ⟨y, show f i y ∈ Z from hy.symm ▸ hx⟩
  obtain ⟨W, hW⟩ :=
    (IrreducibleCloseds.orderIsoOfIsOpenEmbedding (f i) (ho i)).surjective ⟨Z, hZ⟩
  have he : IrreducibleCloseds.map (f i) (ho i).continuous W = Z :=
    congrArg Subtype.val hW
  rw [← he, (ho i).coheight_map]
  exact (coheight_le_krullDim W).trans (hd i)

theorem openDimension (U : ι → Opens X) (hc : ∀ x : X, ∃ i, x ∈ U i)
    {d : WithBot ℕ∞} (hd : ∀ i, topologicalKrullDim (U i) ≤ d) :
    topologicalKrullDim X ≤ d := by
  refine openEmbeddingDimension (Y := fun i => ↥(U i)) (fun _ => Subtype.val)
    (fun i => (U i).isOpen.isOpenEmbedding_subtypeVal) ?_ hd
  intro x
  obtain ⟨i, hi⟩ := hc x
  exact ⟨i, ⟨x, hi⟩, rfl⟩

theorem openDimension_eq_iSup (U : ι → Opens X) (hc : ∀ x : X, ∃ i, x ∈ U i) :
    topologicalKrullDim X = ⨆ i, topologicalKrullDim (U i) := by
  exact le_antisymm (openDimension U hc (fun i => le_iSup (fun j => topologicalKrullDim (U j)) i))
    (iSup_le fun i => topologicalKrullDim_subspace_le X (U i))

end Q484.Local
