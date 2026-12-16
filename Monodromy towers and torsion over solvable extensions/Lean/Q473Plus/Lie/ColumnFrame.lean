import Mathlib
namespace Q473Plus.Lie.Nearby
open Matrix
variable {V F I J : Type} [CommRing V] [Field F] [Algebra V F]
    [Fintype I] [DecidableEq I] [Fintype J]

theorem column_frame (Z : Submodule V (I → F)) (v : J → I → F)
    (sp : Z = Submodule.span V (Set.range v)) (li : LinearIndependent F v)
    (full : ∀ i, Pi.single i (1 : F) ∈ Z) :
    ∃ (e : J ≃ I) (P Q : Matrix I I F), Q * P = 1 ∧ P * Q = 1 ∧
      Z = Submodule.span V (Set.range (fun j => fun i => Q i j)) ∧
      ∀ j i, Q i (e j) = v j i := by
  have hsub : Z ≤ (Submodule.span F (Set.range v)).restrictScalars V := by
    rw [sp]
    exact Submodule.span_le.mpr (fun _ h => Submodule.subset_span h)
  have top : ⊤ ≤ Submodule.span F (Set.range v) := by
    intro x _
    have e : x = ∑ i, x i • Pi.single i (1 : F) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hsub (full i))
  let b := Module.Basis.mk li top
  have card : Fintype.card J = Fintype.card I := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card]
  let e := Fintype.equivOfCardEq card
  let Q : Matrix I I F := Matrix.of (fun i j => v (e.symm j) i)
  have unit : IsUnit Q := Matrix.linearIndependent_col_iff_isUnit.mp
    (li.comp e.symm e.symm.injective)
  obtain ⟨q,hq⟩ := unit
  refine ⟨e,↑q⁻¹,Q,by rw [← hq]; simp,by rw [← hq]; simp,?_,?_⟩
  · rw [sp]
    have he : (fun j => fun i => Q i j) = v ∘ e.symm := rfl
    rw [he,Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
  · intro j i
    change v (e.symm (e j)) i = _
    rw [e.symm_apply_apply]
end Q473Plus.Lie.Nearby
