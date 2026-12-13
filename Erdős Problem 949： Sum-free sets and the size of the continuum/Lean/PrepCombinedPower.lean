import PrepPower
import PrepShapeSize
import PrepTowerPower

open FirstOrder FirstOrder.Language Erdos1127 E949.PrepTower
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem combined_power {F : M} (t : Tower F) {Q : ForcingPoset M}
    (master : Lists.Master (poset (κ F)) Q)
    {G : Set M} (hG : IsGenericFilter (prodPoset (poset (κ F)) Q) G) :
    CardLeM (funsM (omegaM (ForcingExt _ hG)) (embedG _ hG (κ F))) (embedG _ hG (κ F)) := by
  have sub := t.card.1.1 _ t.index_lt
  have hi : IsInfCardinalM (κ F) :=
    ⟨t.card,t.card.1.1 _ (sub _ (succCardM_spec omegaM_isCardinal).2.2.1)⟩
  exact Lists.master_power _ Q hG master hi
    (poset_bound hi (cardLeM_of_subM sub) t.exponent) t.exponent

#print axioms combined_power
end E949.Prep.Code

