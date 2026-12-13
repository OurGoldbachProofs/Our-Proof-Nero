import PrepPower

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Lists
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable (P Q : ForcingPoset M)
variable {G : Set M} (hG : IsGenericFilter (prodPoset P Q) G)
local notation "ω₁" => succCardM (omegaM M)

theorem small_segment {a : M} (ha : a ∈ₘ ω₁) : CardLeM a (omegaM M) := by
  have hs := succCardM_spec (M := M) omegaM_isCardinal
  have c := cardM_isCardinal a
  have h : cardM a ∈ₘ ω₁ := by
    rcases ord_trichotomy c.1 (isOrdinalM_mem hs.1.1 ha) with lt | eq | gt
    · exact ord_mem_trans hs.1.1 lt ha
    · exact eq.symm ▸ ha
    · exact (c.2 _ gt (cardEqM_symm (cardM_cardEq a))).elim
  exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq a)))
    (cardLeM_of_subM (hs.2.2.2 _ h c))

theorem lists_preserve (lists : HasLists P Q hG ω₁) :
    IsCardinalM (embedG (prodPoset P Q) hG ω₁) := by
  let T := prodPoset P Q
  have hs := succCardM_spec (M := M) omegaM_isCardinal
  refine ⟨(embedG_isOrdinalM T hG).mpr hs.1.1,?_⟩
  intro b hb eq
  obtain ⟨a,ha,rfl⟩ := (mem_embedG_iff T hG b ω₁).mp hb
  have count := Nice.embed_cardLe T hG (small_segment ha)
  rw [embedG_omegaM] at count
  have collapse := cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm eq)) count
  obtain ⟨f,hf,onto⟩ := exists_surj_of_cardLeM collapse
    ⟨_,(embedG_mem_iff T hG).mpr hs.2.2.1⟩
  obtain ⟨K,_,small,read⟩ := lists f hf
  have d := defFn1_fstM.comp (defFn1_sndM (M := M))
  apply not_cardLeM_of_ord_lt hs.1 hs.2.2.1
  apply cardLeM_trans _ (CHStage.image_bound d small)
  apply cardLeM_of_subM
  intro y hy
  obtain ⟨x,hx,eq'⟩ := onto _ ((embedG_mem_iff T hG).mpr hy)
  rw [← embedG_omegaM T hG] at hx
  obtain ⟨n,hn,rfl⟩ := (mem_embedG_iff T hG _ _).mp hx
  have h := opairM_appM_mem hf (show embedG T hG n ∈ₘ omegaM (ForcingExt T hG) by
    rw [← embedG_omegaM]; exact (embedG_mem_iff T hG).mpr hn)
  rw [eq'] at h
  obtain ⟨p,_,hp⟩ := (read n y hn hy).mp h
  exact (mem_imageM d).mpr ⟨_,hp,by simp only [fstM_opairM,sndM_opairM]⟩

theorem master_preserve (master : Master P Q) :
    IsCardinalM (embedG (prodPoset P Q) hG ω₁) :=
  lists_preserve P Q hG (master_lists P Q hG master ω₁)

#print axioms master_preserve
end E949.Prep.Lists
