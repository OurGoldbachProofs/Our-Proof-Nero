import EncBranchMoveDef
import EncConditionStep
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open E949.Restriction.Padding E949.History
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α]
variable (F : CompleteOrderedFieldM M)


theorem def_frameStep (K : M) : Def2 M (frameStep F K) :=
  def_MoveM (def_frameVectors F) (def_frameAdd F K)

theorem def_frameCondition (K O : M) : Def1 M (frameCondition F K O) :=
  condition_def _ (def_frameStep F K) (def_goodM (def_frameAdd F K))

#print axioms def_frameCondition
end
end E949.Enc
