import Erdos1127.Forcing.Cardinals
import Erdos1127.Constructible.CH

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing Erdos1127.Constructible
open scoped FirstOrder

namespace E949.Nice
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] [Countable M]
variable (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)

/-- A cardinal at least as large as the ground-model continuum survives ccc forcing. -/
theorem preserve_cardinal {κ : M} (ccc : IsKappaCCM ℙ (succCardM (omegaM M)))
    (hκ : IsInfCardinalM κ) (upper : CardLeM (powersetM (omegaM M)) κ) :
    IsCardinalM (embedG ℙ hG κ) := by
  have reg : IsRegularCardM (succCardM (omegaM M)) :=
    succCardM_isRegular ⟨omegaM_isCardinal,subM_refl _⟩
  have sub := cardM_le_iff.mpr (cardLeM_trans (succCardM_omega_le_powersetM (N := M)) upper)
  rw [cardM_eq_self reg.1.1,cardM_eq_self hκ.1] at sub
  exact kappaCC_preserves_cardinals_ge ℙ hG ccc reg hκ.1 sub

theorem continuum_cardinal {κ : M} (ccc : IsKappaCCM ℙ (succCardM (omegaM M)))
    (hκ : IsInfCardinalM κ) (upper : CardLeM (powersetM (omegaM M)) κ)
    (eq : CardEqM (powersetM (omegaM (ForcingExt ℙ hG))) (embedG ℙ hG κ)) :
    cardM (powersetM (omegaM (ForcingExt ℙ hG))) = embedG ℙ hG κ :=
  (cardM_eq_iff.mpr eq).trans (cardM_eq_self (preserve_cardinal ℙ hG ccc hκ upper))

#print axioms preserve_cardinal
#print axioms continuum_cardinal
end E949.Nice
