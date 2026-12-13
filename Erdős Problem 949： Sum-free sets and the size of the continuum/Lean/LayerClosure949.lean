import Launch949
import EncOmega
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949
open Prep PrepTower
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] {F : M}

theorem layer_closed (t : Tower F) (D : M) :
    IsKappaClosedM (Layer.slicePoset D (seq_regular F)) (index M) := by
  apply Layer.slice_isClosed D (seq_regular F) t.seq_ran _
    (succCardM_isRegular ⟨omegaM_isCardinal,subM_refl _⟩)
  · intro i hi
    rw [seq_app _ hi]
    exact succ_sub omegaM_isCardinal (thetaCard _) (omega_lt_theta _)
  · rw [domM_eq_of_isFuncM t.seq_func]
    exact subM_refl _

theorem tower_uncountable (t : Tower F) : ¬ CardLeM (κ F) (omegaM M) := by
  intro h
  exact not_cardLeM_of_ord_lt t.card (t.card.1.1 _ t.index_lt _
    (succCardM_spec omegaM_isCardinal).2.2.1) h

#print axioms layer_closed
#print axioms tower_uncountable
end E949
