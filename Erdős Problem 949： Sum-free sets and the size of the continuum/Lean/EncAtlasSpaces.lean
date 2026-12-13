import EncAtlas
import EncSyntax
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem atlas_spaces (F : CompleteOrderedFieldM M) (wf : WellFounded (L_ZFC.Mem (M := M)))
    {K : M} (hK : IsInfCardinalM K) :
    Atlas (atlas K (ratSetM F) (rat F 0))
      (vectorAdd K (ratSetM F) (rat F 0) (def_ratAdd F)) where
  localSpace _ h := atlas_present F wf h
  dimension := atlas_all F wf (isInfiniteM_iff_omegaM_le.mpr (cardLeM_of_subM hK.2))

theorem atlas_space_mem {E K Q z : M} (sub : E ⊆ₘ K) (fin : IsFiniteM E) :
    vectors E Q z ∈ₘ atlas K Q z :=
  mem_atlas.mpr ⟨E,sub,fin,rfl⟩

#print axioms atlas_spaces
end E949.Enc
