import PrepProduct
import NiceCount
import BadName
import CHSelect

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder

namespace E949.Prep.Lists
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable (P Q : ForcingPoset M)
variable {G : Set M} (hG : IsGenericFilter (prodPoset P Q) G)

def Master : Prop :=
  ∀ R : M → M → Prop, Def2 M R → ∀ p, p ∈ₘ (prodPoset P Q).P →
  ∃ u D, u ∈ₘ (prodPoset P Q).P ∧ ple (prodPoset P Q) u p ∧ D ⊆ₘ (prodPoset P Q).P ∧ CardLeM D (omegaM M) ∧
    (∀ s, s ∈ₘ D → ple Q (sndM u) (sndM s)) ∧
    ∀ q, q ∈ₘ (prodPoset P Q).P → ple (prodPoset P Q) q u → ∀ n, n ∈ₘ omegaM M → R n q →
      ∃ s, s ∈ₘ D ∧ R n s ∧ compat (prodPoset P Q) q s

def HasLists (κ : M) : Prop :=
  ∀ f : (ForcingExt (prodPoset P Q) hG), IsFuncM f (omegaM (ForcingExt (prodPoset P Q) hG)) ((embedG (prodPoset P Q) hG) κ) →
    ∃ K : M, K ⊆ₘ ((omegaM M ×ₘ κ) ×ₘ P.P) ∧ CardLeM K (omegaM M) ∧
      ∀ n y : M, n ∈ₘ omegaM M → y ∈ₘ κ →
        (opairM ((embedG (prodPoset P Q) hG) n) ((embedG (prodPoset P Q) hG) y) ∈ₘ f ↔ ∃ p, p ∈ projLeftG G ∧ opairM (opairM n y) p ∈ₘ K)

noncomputable def left : (ForcingExt (prodPoset P Q) hG) := domM (mkExt (prodPoset P Q) hG ⟨Gdot (prodPoset P Q),isPName_Gdot (prodPoset P Q)⟩)

theorem mem_left (x : (ForcingExt (prodPoset P Q) hG)) : x ∈ₘ left P Q hG ↔ ∃ p, p ∈ projLeftG G ∧ (embedG (prodPoset P Q) hG) p = x := by
  rw [left,mem_domM]
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨w,hw,h'⟩ := (mem_Gdot_iff (prodPoset P Q) hG _).mp h
    obtain ⟨p,_,q,_,rfl⟩ := mem_prodM.mp (hG.sub_P _ hw)
    rw [embedG_opairM] at h'
    exact ⟨p,⟨q,hw⟩,(opairM_inj h').1.symm⟩
  · rintro ⟨p,⟨q,h⟩,rfl⟩
    exact ⟨(embedG (prodPoset P Q) hG) q,(mem_Gdot_iff (prodPoset P Q) hG _).mpr ⟨_,h,(embedG_opairM (prodPoset P Q) hG p q).symm⟩⟩

theorem meets_def : Def2 (ForcingExt (prodPoset P Q) hG) (fun K z => ∃ p, p ∈ₘ left P Q hG ∧ opairM z p ∈ₘ K) :=
  Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const _)).and def3_mem_opairM)

noncomputable def decode (κ : M) (K : (ForcingExt (prodPoset P Q) hG)) : (ForcingExt (prodPoset P Q) hG) :=
  sepM (omegaM (ForcingExt (prodPoset P Q) hG) ×ₘ (embedG (prodPoset P Q) hG) κ) (Def1.of_def2_left K (meets_def P Q hG))

theorem decode_def (κ : M) : DefFn1 (ForcingExt (prodPoset P Q) hG) (decode P Q hG κ) :=
  CH.fiber_def _ (meets_def P Q hG)

theorem lists_bound {κ : M} (lists : HasLists P Q hG κ) (hκ : IsInfCardinalM κ)
    (hp : CardLeM P.P κ) (power : CardLeM (funsM (omegaM M) κ) κ) :
    CardLeM (funsM (omegaM (ForcingExt (prodPoset P Q) hG)) ((embedG (prodPoset P Q) hG) κ)) ((embedG (prodPoset P Q) hG) κ) := by
  have hw := cardLeM_prod hκ (cardLeM_of_subM hκ.2) (cardLeM_refl κ)
  have hc := CHStage.smallSub_bound hκ (cardLeM_trans
    (CHStage.funs_mono (cardLeM_prod hκ hw hp)) power)
  have dd := decode_def P Q hG κ
  apply cardLeM_trans _ (CHStage.image_bound dd (Nice.embed_cardLe (prodPoset P Q) hG hc))
  apply cardLeM_of_subM
  intro f hf
  have h := mem_funsM.mp hf
  obtain ⟨K,sub,small,spec⟩ := lists f h
  refine (mem_imageM dd).mpr ⟨(embedG (prodPoset P Q) hG) K,(embedG_mem_iff (prodPoset P Q) hG).mpr
    (CHStage.mem_smallSub.mpr ⟨sub,small⟩),?_⟩
  apply extM
  intro z
  unfold decode
  rw [mem_sepM]
  by_cases hz : z ∈ₘ (omegaM (ForcingExt (prodPoset P Q) hG) ×ₘ (embedG (prodPoset P Q) hG) κ)
  · obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp hz
    rw [← embedG_omegaM (prodPoset P Q) hG] at ha
    obtain ⟨n,hn,rfl⟩ := (mem_embedG_iff (prodPoset P Q) hG _ _).mp ha
    obtain ⟨y,hy,rfl⟩ := (mem_embedG_iff (prodPoset P Q) hG _ _).mp hb
    rw [spec n y hn hy]
    constructor
    · rintro ⟨_,p,hp',hk⟩
      obtain ⟨q,hq,rfl⟩ := (mem_left P Q hG _).mp hp'
      rw [← embedG_opairM,← embedG_opairM,embedG_mem_iff] at hk
      exact ⟨q,hq,hk⟩
    · rintro ⟨q,hq,hk⟩
      refine ⟨hz,(embedG (prodPoset P Q) hG) q,(mem_left P Q hG _).mpr ⟨q,hq,rfl⟩,?_⟩
      rw [← embedG_opairM,← embedG_opairM,embedG_mem_iff]
      exact hk
  · exact ⟨fun h' => (hz h'.1).elim,fun h' => (hz (h.1 z h')).elim⟩

#print axioms lists_bound
end E949.Prep.Lists

