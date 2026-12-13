/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Adapted from NormalMeasure and PosConsistency to arbitrary forcing posets.
import CHStage
import Erdos1127.Forcing.Cardinals

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder

namespace E949.Prep

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem finite_closed (P : ForcingPoset M) : IsKappaClosedM P (omegaM M) := by
  refine ⟨⟨omegaM_isCardinal, subM_refl _⟩, ?_⟩
  intro n s _ hn hs chain
  have hP : Def1 M (fun x => x = emptyM M ∨ ∃ k : M, k ∈ₘ omegaM M ∧ x = succOrdM k) :=
    (Def1.eq_const (emptyM M)).or
      (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM M))).and
        (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
  rcases omegaM_ind hP (Or.inl rfl) (fun k hk _ => Or.inr ⟨k,hk,rfl⟩) n hn with rfl|⟨k,_,rfl⟩
  · exact ⟨P.one,P.one_mem,fun a ha => (notMem_emptyM a ha).elim⟩
  · have hk : k ∈ₘ succOrdM k := mem_succOrdM.mpr (.inl rfl)
    refine ⟨_,appM_mem hs hk,?_⟩
    intro a ha
    rcases mem_succOrdM.mp ha with rfl|h
    · exact ple_refl P (appM_mem hs hk)
    · exact chain a k ha hk h

theorem fin_abs [Countable M] (P : ForcingPoset M) {G : Set M}
    (hG : IsGenericFilter P G) (K : M) :
    embedG P hG (finSubM K) = finSubM (embedG P hG K) := by
    symm
    have hcl := finite_closed P
    apply extM; intro x
    rw [mem_finSubM, mem_embedG_iff]
    constructor
    · rintro ⟨hxsub, hxfin⟩
      obtain ⟨g, hgbij⟩ := cardM_cardEq x
      have hcard_om : cardM x ∈ₘ omegaM (ForcingExt P hG) := isFiniteM_iff_cardM_mem_omegaM.mp hxfin
      rw [← embedG_omegaM P hG] at hcard_om
      rcases (mem_embedG_iff P hG _ (omegaM M)).mp hcard_om with ⟨n₀, hn₀, hcard_eq⟩
      have hg_fn : IsFuncM g (embedG P hG n₀) (embedG P hG K) :=
        by
          rw [← hcard_eq]
          constructor
          · intro p hp
            obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp (hgbij.1.1.1 _ hp)
            exact opairM_mem_prodM.mpr ⟨ha,hxsub _ hb⟩
          · intro i hi
            obtain ⟨a,ha,hp,uniq⟩ := hgbij.1.1.2 i hi
            exact ⟨a,hxsub _ ha,hp,uniq⟩
      obtain ⟨g₀, hg₀_fn, hg_eq⟩ := kappaClosed_no_new_seq P hG hcl (isOrdinalM_mem omegaM_isOrdinal hn₀) hn₀ hg_fn
      refine ⟨ranM g₀, mem_finSubM.mpr ⟨fun y hy => ?_, ?_⟩, ?_⟩
      · rcases mem_ranM.mp hy with ⟨j, hj⟩; exact (opairM_mem_prodM.mp (hg₀_fn.1 _ hj)).2
      · have hle : CardLeM (ranM g₀) n₀ :=
          CHStage.range_bound hg₀_fn (cardLeM_of_subM (subM_refl _))
        have hc_le : cardM (ranM g₀) ⊆ₘ n₀ := by
          have := cardM_le_iff.mpr hle; rwa [cardM_eq_self (omegaM_mem_isCardinal hn₀)] at this
        exact isFiniteM_iff_cardM_mem_omegaM.mpr (by
          rcases (ord_sub_iff (cardM_isCardinal _).1 (isOrdinalM_mem omegaM_isOrdinal hn₀)).mp hc_le with h | h
          · exact omegaM_isOrdinal.1 n₀ hn₀ _ h
          · exact h ▸ hn₀)
      · apply extM; intro y
        rw [mem_embedG_iff]
        constructor
        · intro hyx
          obtain ⟨j, hj, hgj⟩ := hgbij.2 y hyx
          rw [hcard_eq] at hj
          rcases (mem_embedG_iff P hG j n₀).mp hj with ⟨j₀, hj₀, rfl⟩
          refine ⟨g₀ ⬝ₘ j₀, mem_ranM.mpr ⟨j₀, opairM_appM_mem hg₀_fn hj₀⟩, ?_⟩
          rw [← hgj, hg_eq, embedG_appM P hG hg₀_fn hj₀]
        · rintro ⟨y₀, hy₀, rfl⟩
          rcases mem_ranM.mp hy₀ with ⟨j₀, hj₀⟩
          have hj₀_n := (opairM_mem_prodM.mp (hg₀_fn.1 _ hj₀)).1
          have hy_eq : y₀ = (g₀ ⬝ₘ j₀) := (appM_eq_of_mem hg₀_fn hj₀).symm
          rw [hy_eq, ← embedG_appM P hG hg₀_fn hj₀_n, ← hg_eq]
          exact appM_mem hgbij.1.1 (hcard_eq.symm ▸ (embedG_mem_iff P hG).mpr hj₀_n)
    · rintro ⟨x₀, hx₀, rfl⟩
      obtain ⟨hxsub, hxfin⟩ := mem_finSubM.mp hx₀
      obtain ⟨g, hgbij⟩ := cardM_cardEq x₀
      refine ⟨(embedG_subM P hG).mpr hxsub, isFiniteM_iff_cardM_mem_omegaM.mpr ?_⟩
      have hcard_eq : cardM (embedG P hG x₀) = embedG P hG (cardM x₀) :=
        (cardEqM_iff_eq (cardM_isCardinal _)
          (omegaM_mem_isCardinal (embedG_omegaM P hG ▸ (embedG_mem_iff P hG).mpr (isFiniteM_iff_cardM_mem_omegaM.mp hxfin)))).mp
          (cardEqM_trans (cardM_cardEq _) (cardEqM_symm ⟨embedG P hG g, (embedG_isBijM P hG).mpr hgbij⟩))
      rw [hcard_eq, ← embedG_omegaM P hG]
      exact (embedG_mem_iff P hG).mpr (isFiniteM_iff_cardM_mem_omegaM.mp hxfin)

#print axioms fin_abs
end E949.Prep
