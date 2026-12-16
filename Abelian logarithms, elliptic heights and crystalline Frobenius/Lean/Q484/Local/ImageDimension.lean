import Mathlib

namespace Q484.Local
open TopologicalSpace Order Set
open scoped ENat

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [QuasiSober Y]

private theorem imageDim_lift (f : X → Y) (hf : Continuous f) (hc : IsClosedMap f)
    (D : IrreducibleCloseds Y) (S : Set X) (hs : IsClosed S)
    (hd : (D : Set Y) ⊆ f '' S) :
    ∃ C : IrreducibleCloseds X, (C : Set X) ⊆ S ∧ f '' (C : Set X) = D := by
  let y := D.isIrreducible.genericPoint
  have hy : closure ({y} : Set Y) = D := D.isIrreducible.closure_genericPoint D.isClosed
  obtain ⟨x,hx,hxy⟩ := hd (show y ∈ (D : Set Y) by
    rw [← hy]; exact subset_closure (mem_singleton y))
  refine ⟨⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩,
    closure_minimal (singleton_subset_iff.mpr hx) hs, ?_⟩
  change f '' closure {x} = (D : Set Y)
  apply Subset.antisymm
  · exact image_subset_iff.mpr (closure_minimal (singleton_subset_iff.mpr
      (show f x ∈ (D : Set Y) by rw [hxy,← hy]; exact subset_closure (mem_singleton y)))
      (D.isClosed.preimage hf))
  · rw [← hy]
    exact closure_minimal (singleton_subset_iff.mpr ⟨x,subset_closure (mem_singleton x),hxy⟩)
      (hc _ isClosed_closure)

private theorem imageDim_height (f : X → Y) (hf : Continuous f) (hc : IsClosedMap f)
    (n : ℕ) (C : IrreducibleCloseds X) (D : IrreducibleCloseds Y)
    (he : f '' (C : Set X) = D) (hn : height C ≤ n) : height D ≤ n := by
  induction n generalizing C D with
  | zero =>
    apply height_le_coe_iff.mpr
    intro d hd
    obtain ⟨c,hle,he'⟩ := imageDim_lift f hf hc d C C.isClosed (by rw [he]; exact hd.le)
    have hlt : c < C := lt_of_le_of_ne (show c ≤ C from hle) (by
      intro h; subst c; exact hd.ne (SetLike.coe_injective (he'.symm.trans he)))
    have h := height_le_coe_iff.mp hn c hlt
    simp at h
  | succ n ih =>
    apply height_le_coe_iff.mpr
    intro d hd
    obtain ⟨c,hle,he'⟩ := imageDim_lift f hf hc d C C.isClosed (by rw [he]; exact hd.le)
    have hlt : c < C := lt_of_le_of_ne (show c ≤ C from hle) (by
      intro h; subst c; exact hd.ne (SetLike.coe_injective (he'.symm.trans he)))
    have h := height_le_coe_iff.mp hn c hlt
    have aux (a : ℕ∞) : a < (↑(n+1 : ℕ) : ℕ∞) ↔ a ≤ n := by
      rw [Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (ENat.coe_ne_top n)]
    exact (aux _).mpr (ih c d he' ((aux _).mp h))

theorem closedSurjectionDimension (f : X → Y) (hf : Continuous f) (hc : IsClosedMap f)
    (hs : Function.Surjective f) : topologicalKrullDim Y ≤ topologicalKrullDim X := by
  unfold topologicalKrullDim
  rw [krullDim_eq_iSup_height]
  apply iSup_le
  intro D
  obtain ⟨C,_,he⟩ := imageDim_lift f hf hc D univ isClosed_univ (by
    rw [image_univ,hs.range_eq]; exact subset_univ _)
  refine le_trans (WithBot.coe_le_coe.mpr ?_) (height_le_krullDim C)
  generalize h : height C = a
  rcases eq_or_ne a ⊤ with ha | ha
  · rw [ha]; exact le_top
  · rw [← ENat.coe_toNat ha]
    exact imageDim_height f hf hc _ C D he (by rw [h, ENat.coe_toNat ha])

theorem closedImageDimension (f : X → Y) (hf : Continuous f) (hc : IsClosedMap f) :
    topologicalKrullDim (closure (Set.range f)) ≤ topologicalKrullDim X := by
  rw [hc.isClosed_range.closure_eq]
  letI : QuasiSober (Set.range f) := hc.isClosed_range.isClosedEmbedding_subtypeVal.quasiSober
  apply closedSurjectionDimension (Set.rangeFactorization f) (hf.subtype_mk _)
    _ Set.rangeFactorization_surjective
  intro s hs
  have he : Set.rangeFactorization f '' s = Subtype.val ⁻¹' (f '' s) := by
    ext y
    exact ⟨fun ⟨x,hx,hxy⟩ => ⟨x,hx,congrArg Subtype.val hxy⟩,
      fun ⟨x,hx,hxy⟩ => ⟨x,hx,Subtype.ext hxy⟩⟩
  rw [he]
  exact (hc s hs).preimage continuous_subtype_val

end Q484.Local


