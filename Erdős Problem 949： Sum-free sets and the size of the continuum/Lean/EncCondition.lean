import EncMoveAbs
import EncConditionDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open E949.Restriction.Padding E949.History
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α]
variable (F : CompleteOrderedFieldM M)



theorem frameCondition_iff (wf : WellFounded (L_ZFC.Mem (M := M)))
    {K O : M} (inf : Infinite (members K)) {ord : α → M} (ho : Set.range ord = members O)
    (lo : ∀ i j, ord i ∈ₘ ord j ↔ i < j) (zero : ord ⊥ = emptyM M)
    {a : M} {X : Frame α} (ha : a ∈ₘ frameUniverse F K O) (rep : FrameRep ord (rat F) a X) :
    frameCondition F K O a ↔ E949.Restriction.Condition Move Good (full X) := by
  refine frameCondition_of_move F wf inf ho lo zero ?_ ha rep
  intro a b X Y ha hb A B
  have subA := frame_sub F ha
  have subB := frame_sub F hb
  exact moveM_iff wf A B lo zero (rat_inj F) (framePresentation F wf A subA)
    (framePresentation F wf B subB) (frameGraph F wf A subA) (frameGraph F wf B subB)
    (V := frameVectors F) rfl rfl rfl

#print axioms frameCondition_iff
end
end E949.Enc
