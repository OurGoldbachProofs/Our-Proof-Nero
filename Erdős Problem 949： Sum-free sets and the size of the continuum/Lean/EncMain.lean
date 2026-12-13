import EncMainBase
import EncCondition
import EncPosetInfinite


open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.Enc
open E949.Iso E949.External E949.Restriction E949.Restriction.Padding E949.History

variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] {ι α : Type}
    [LinearOrder α] [OrderBot α]
    (F : CompleteOrderedFieldM M) (wf : WellFounded (L_ZFC.Mem (M := M)))
    {K O : M} (hk : IsInfCardinalM K)
    (g : FrameInputs M) (data : Data ι α) {idx : ι → M} {ord : α → M}
    (hi : Function.Injective idx) (ki : Set.range idx = members K)
    (ho : Set.range ord = members O)
    (lo : ∀ i j, ord i ∈ₘ ord j ↔ i < j) (zero : ord ⊥ = emptyM M)
    (ht : ∀ i, g.ht (idx i) = ord (data.ht i))
    (pr : ∀ i j, g.pair (idx i) (idx j) = ord (data.pair i j))
    (cl : ∀ i j k, g.cl (idx i) (idx j) (idx k) ↔ k ∈ data.closure i j)

include wf hk hi ki ho lo zero ht pr cl in
theorem main_order :
    ∃ A : M, RealizesPieces idx (rat F) data A ∧
      Family A (vectors K (ratSetM F) (rat F 0)) := by
  apply main_of_condition F wf hk g data hi ki ho ht pr cl (def_frameCondition F K O)
  intro a X ha rep
  exact frameCondition_iff F wf (infinite_members hk) ho lo zero ha rep

#print axioms main_order
end E949.Enc
