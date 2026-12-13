import EncConditionBase
import EncAtlas
import EncMoveRule
import EncMoveBridge
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open E949.Restriction.Padding E949.History
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α]
variable (F : CompleteOrderedFieldM M)

def frameVectors (a : M) := vectors (fCoord a) (ratSetM F) (rat F 0)
theorem def_frameVectors : DefFn1 M (frameVectors F) :=
  def_fCoord.comp (def_vectors (ratSetM F) (rat F 0))

def frameAdd (K : M) := vectorAdd K (ratSetM F) (rat F 0) (def_ratAdd F)
theorem def_frameAdd (K : M) : DefFn2 M (frameAdd F K) := def_vectorAdd _ _ _ _

def frameStep (K : M) := MoveM (frameVectors F) (frameAdd F K) (def_frameAdd F K)

def frameCondition (K O : M) :=
  Condition (frameUniverse F K O) (frameStep F K) (GoodM (frameAdd F K))

theorem frameCondition_of_move (wf : WellFounded (L_ZFC.Mem (M := M)))
    {K O : M} (inf : Infinite (members K)) {ord : α → M} (ho : Set.range ord = members O)
    (lo : ∀ i j, ord i ∈ₘ ord j ↔ i < j) (zero : ord ⊥ = emptyM M)
    (step : ∀ {a b : M} {X Y : Frame α}, a ∈ₘ frameUniverse F K O → b ∈ₘ frameUniverse F K O →
      FrameRep ord (rat F) a X → FrameRep ord (rat F) b Y →
      (frameStep F K a b ↔ fullMove X Y))
    {a : M} {X : Frame α} (ha : a ∈ₘ frameUniverse F K O) (rep : FrameRep ord (rat F) a X) :
    frameCondition F K O a ↔ E949.Restriction.Condition Move Good (full X) := by
  apply encoded_condition F wf inf ho lo zero (edge := frameStep F K) (fun _ _ h => h.1) step _ ha rep
  intro a X Y _ A _ move lab _ _
  exact moveM_spectrum A lab move

#print axioms frameCondition_of_move
end
end E949.Enc
