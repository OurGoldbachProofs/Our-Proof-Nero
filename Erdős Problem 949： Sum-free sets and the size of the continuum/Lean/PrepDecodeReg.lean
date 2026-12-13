import PrepMatrixCC
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.PrepTower
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem regular_of_preserved_successor (P : ForcingPoset M) {G : Set M}
    (hG : IsGenericFilter P G) {A : M} (ha : IsInfCardinalM A)
    (card : IsCardinalM (embedG P hG (succCardM A))) :
    IsRegularCardM (embedG P hG (succCardM A)) := by
  have inf : IsInfCardinalM (cardM (embedG P hG A)) := by
    apply infCard_of_omega
    rw [← embedG_omegaM,embedG_subM]
    exact ha.2
  have eq : embedG P hG (succCardM A) = succCardM (cardM (embedG P hG A)) := by
    apply succCardM_unique _ (succCardM_spec inf.1)
    have h := (embedG_mem_iff P hG).mpr (succCardM_spec ha.1).2.2.1
    refine ⟨card,inf.1,?_,?_⟩
    · have a := (embedG_isOrdinalM P hG).mpr ha.1.1
      rcases (ord_sub_iff inf.1.1 a).mp (cardM_sub_ord a) with lt|eq
      · exact card.1.1 _ h _ lt
      · rw [eq]; exact h
    · intro c hc ic
      obtain ⟨b,hb,rfl⟩ := (mem_embedG_iff P hG _ _).mp hc
      have sub := (succCardM_spec ha.1).2.2.2 _ hb (embedG_isCardinalM_down P hG ic)
      have le := cardM_le_iff.mpr (cardLeM_of_subM ((embedG_subM P hG).mpr sub))
      rw [cardM_eq_self ic] at le
      exact le
  rw [eq]
  exact succCardM_isRegular inf

namespace Code
variable {N : Type} [L_ZFC.Structure N] [N ⊨ ZFC] [Countable N]
    {F : N} (t : Tower F) (merge : Merge (κ F)) (D : N) {G : Set N}
    (hG : IsGenericFilter (prodPoset (poset (κ F)) (Layer.slicePoset D (seq_regular F))) G)
include t merge

theorem combined_reg {i : N} (hi : i ∈ₘ index N) :
    IsRegularCardM (embedG _ hG (F ⬝ₘ i)) := by
  have c := split_preserves hG (t.joint_split D _ (stage_cc t (coding _ merge) hi) hi)
  rw [t.step _ hi] at c ⊢
  exact regular_of_preserved_successor _ hG
    (infCard_of_omega (fun a ha => mem_powersetM.mpr
      ((thetaCard _).1.1 _ ((thetaCard _).1.1 _ (omega_lt_theta _) a ha)))) c

theorem combined_lim : ∀ a, a ∈ₘ embedG _ hG (κ F) → IsInfCardinalM a →
    succCardM a ∈ₘ embedG _ hG (κ F) := by
  intro a ha ca
  obtain ⟨x,hx,rfl⟩ := (mem_embedG_iff _ hG _ _).mp ha
  obtain ⟨i,hi,xi⟩ := t.union_iff.mp hx
  have c := combined_reg t merge D hG hi
  have sub := succ_sub ca.1 c.1.1 ((embedG_mem_iff _ hG).mpr xi)
  have h := (embedG_mem_iff _ hG).mpr (t.next hi)
  rcases (ord_sub_iff (succCardM_spec ca.1).1.1 c.1.1.1).mp sub with lt|eq
  · exact (combined_card t merge D hG).1.1 _ h _ lt
  · rw [eq]; exact h

#print axioms combined_reg
#print axioms combined_lim
end Code
end E949.Prep
