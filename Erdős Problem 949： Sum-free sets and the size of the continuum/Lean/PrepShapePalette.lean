import PrepMorassRep
import PrepSmall
import Erdos1127.Constructible.CH
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep.Code
noncomputable def palette (M : Type) [L_ZFC.Structure M] [M ⊨ ZFC] : M :=
  let N := smallSub (omegaM M) (powersetM (omegaM M) ×ₘ succCardM (omegaM M))
  let E := smallSub (omegaM M) ((omegaM M ×ₘ omegaM M) ×ₘ succCardM (omegaM M))
  (((N ×ₘ N) ×ₘ (powersetM (omegaM M) ×ₘ powersetM (omegaM M))) ×ₘ E) ×ₘ succCardM (omegaM M)

theorem palette_bound (M : Type) [L_ZFC.Structure M] [M ⊨ ZFC] :
    CardLeM (palette M) (cardM (powersetM (omegaM M))) := by
  have hω : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩
  have hκ := cardM_isCardinal (powersetM (omegaM M))
  have lt := cardM_lt_iff.mpr (Constructible.cantor_cardLtM (omegaM M))
  rw [cardM_eq_self hω.1] at lt
  have h : IsInfCardinalM (cardM (powersetM (omegaM M))) := ⟨hκ,hκ.1.1 _ lt⟩
  have one : CardLeM (succCardM (omegaM M)) (cardM (powersetM (omegaM M))) := by
    apply cardLeM_of_subM
    have hs := succCardM_spec hω.1
    rcases ord_trichotomy hs.1.1 hκ.1 with h1|h2|h3
    · exact hκ.1.1 _ h1
    · rw [h2]; exact subM_refl _
    · exact (mem_irreflM _ (hs.2.2.2 _ h3 hκ _ lt)).elim
  have w := cardLeM_of_subM h.2
  have pw := cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq (powersetM (omegaM M))))
  have n := smallSub_bound h (funs_power hω _ (cardLeM_prod h pw one))
  have e := smallSub_bound h (funs_power hω _ (cardLeM_prod h (cardLeM_prod h w w) one))
  exact cardLeM_prod h (cardLeM_prod h
    (cardLeM_prod h (cardLeM_prod h n n) (cardLeM_prod h pw pw)) e) one
#print axioms palette_bound
end E949.Prep.Code
