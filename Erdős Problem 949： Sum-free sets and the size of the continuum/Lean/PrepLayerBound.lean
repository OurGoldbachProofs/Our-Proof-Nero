import NiceCount
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem embed_lt (P : ForcingPoset M) {G : Set M} (hG : IsGenericFilter P G)
    {X θ k : M} (lt : CardLtM X θ) (sub : θ ⊆ₘ k)
    (card : IsCardinalM (embedG P hG k)) :
    CardLtM (embedG P hG X) (embedG P hG k) := by
  have small : CardLtM X k := by
    refine ⟨cardLeM_trans lt.1 (cardLeM_of_subM sub),fun eq => lt.2 ?_⟩
    exact cardLeM_antisymm lt.1 (cardLeM_trans (cardLeM_of_subM sub)
      (cardLeM_of_cardEqM (cardEqM_symm eq)))
  have mem := cardM_lt_iff.mpr small
  rw [cardM_eq_self (embedG_isCardinalM_down P hG card)] at mem
  refine ⟨Nice.embed_cardLe P hG small.1,fun eq => ?_⟩
  apply not_cardLeM_of_ord_lt card ((embedG_mem_iff P hG).mpr mem)
  exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm eq))
    (Nice.embed_cardLe P hG (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq X))))
#print axioms embed_lt
end E949.Prep
