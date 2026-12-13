import EncMoveSpec
import EncBranch
import EncDanger
import EncDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.Restriction E949.Restriction.Padding
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

def oldUnion (a l r : M) := moveSpec l (fSpec a) ∪ₘ moveSpec r (fSpec a)

def stepSum (add : M → M → M) (l r p : M) :=
  add (moveVector l p) (moveVector r p)

def MoveM (V : M → M) (add : M → M → M) (had : DefFn2 M add) (a b : M) : Prop :=
  (∀ v : M, v ∈ₘ fSpec b → domM v ⊆ₘ fCoord b) ∧
  ∃ l r : M, IsInjM l (fCoord a) (fCoord b) ∧ IsInjM r (fCoord a) (fCoord b) ∧
  BranchM a b l ∧ BranchM a b r ∧ fCoord b = (ranM l ∪ₘ ranM r) ∧
    ((CopyTableM a b l r False (emptyM M) ∧ fSpec b = oldUnion a l r) ∨
     ∃ p j U w : M, DangerM (V a) add had a p j U ∧ ¬ (l ⬝ₘ j) = (r ⬝ₘ j) ∧
       CopyTableM a b l r True (moveActiveM (moveSpec l U)) ∧
       w ∈ₘ V b ∧ add (stepSum add l r p) w = emptyM M ∧
       fSpec b = (oldUnion a l r ∪ₘ pairM (stepSum add l r p) w))
end
end E949.Enc
