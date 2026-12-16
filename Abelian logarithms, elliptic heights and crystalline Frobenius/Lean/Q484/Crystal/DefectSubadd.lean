import Mathlib

namespace Q484.Crystal
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
open Cardinal Module
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem defect_trdeg_add (F A E : Type) [Field F] [Field A] [Field E]
    [Algebra F A] [Algebra F E] [Algebra A E] [IsScalarTower F A E] :
    Algebra.trdeg F E = Algebra.trdeg F A + Algebra.trdeg A E :=
  (trdeg_add_eq F A (A := E)).symm

theorem defect_subadd (F : Type) {K : Type} [Field F] [Field K] [Algebra F K]
    (A B : IntermediateField F K) :
    Algebra.trdeg F ↥(A ⊔ B) ≤ Algebra.trdeg F A + Algebra.trdeg F B := by
  let E := IntermediateField.adjoin A (B : Set K)
  have hin : A ⊔ B ≤ E.restrictScalars F := by
    apply sup_le
    · intro x hx
      exact E.algebraMap_mem (⟨x,hx⟩ : A)
    · intro x hx
      exact IntermediateField.subset_adjoin A (B : Set K) hx
  let f : ↥(A ⊔ B) →ₐ[F] E := IntermediateField.inclusion hin
  refine (trdeg_le_of_injective f f.injective).trans ?_
  rw [defect_trdeg_add F A E]
  apply add_le_add (le_refl _)
  let S : Set E := {x | (x : K) ∈ B}
  have he : (IntermediateField.adjoin A S).map E.val = E := by
    rw [IntermediateField.adjoin_map]
    have him : E.val '' S = (B : Set K) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, IntermediateField.subset_adjoin A (B : Set K) hx⟩, hx, rfl⟩
    rw [him]
  let _ : Algebra.IsAlgebraic (Algebra.adjoin A S) E := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    constructor
    intro x
    have hx : (x : K) ∈ (IntermediateField.adjoin A S).map E.val := by
      rw [he]
      exact x.property
    obtain ⟨y,hy,hyx⟩ := hx
    have heq : y = x := E.val.injective hyx
    subst y
    exact isAlgebraic_algebraMap (⟨x,hy⟩ : IntermediateField.adjoin A S)
  obtain ⟨t,ht,hb⟩ := exists_isTranscendenceBasis_subset (R := ↥A) S
  let y : t → B := fun i => ⟨i.val.val, ht i.property⟩
  have hi : AlgebraicIndependent F y := by
    apply AlgebraicIndependent.of_comp (x := y) B.val
    exact AlgebraicIndependent.restrictScalars (algebraMap F A).injective
      (hb.1.map' (f := E.val) E.val.injective)
  rw [← hb.cardinalMk_eq_trdeg]
  simpa using hi.lift_cardinalMk_le_trdeg

end Q484.Crystal

