import NiceCount
import NiceDecode

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder

namespace E949.Nice
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)

/-- Every ground-model subset remains a subset in the extension. -/
theorem embed_powerset_sub (X : M) :
    embedG ℙ hG (powersetM X) ⊆ₘ powersetM (embedG ℙ hG X) := by
  intro a ha
  obtain ⟨A,hA,rfl⟩ := (mem_embedG_iff ℙ hG a (powersetM X)).mp ha
  exact mem_powersetM.mpr ((embedG_subM ℙ hG).mpr (mem_powersetM.mp hA))

theorem continuum_lower {κ : M} (lower : CardLeM κ (powersetM (omegaM M))) :
    CardLeM (embedG ℙ hG κ) (powersetM (omegaM (ForcingExt ℙ hG))) := by
  rw [← embedG_omegaM ℙ hG]
  exact cardLeM_trans (embed_cardLe ℙ hG lower)
    (cardLeM_of_subM (embed_powerset_sub ℙ hG (omegaM M)))

theorem continuum_eq {κ : M} (hκ : IsInfCardinalM κ)
    (lower : CardLeM κ (powersetM (omegaM M))) (hp : CardLeM ℙ.P κ)
    (power : CardLeM (funsM (omegaM M) κ) κ)
    (cover : ∀ x : ForcingExt ℙ hG, x ⊆ₘ omegaM (ForcingExt ℙ hG) →
      ∃ K : M, K ∈ₘ names ℙ ∧ decode ℙ hG (embedG ℙ hG K) = x) :
    CardEqM (powersetM (omegaM (ForcingExt ℙ hG))) (embedG ℙ hG κ) :=
  cardLeM_antisymm (continuum_bound ℙ hG hκ hp power (decode_def ℙ hG) cover)
    (continuum_lower ℙ hG lower)

#print axioms continuum_lower
#print axioms continuum_eq
end E949.Nice
