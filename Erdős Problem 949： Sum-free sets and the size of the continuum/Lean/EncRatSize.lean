import EncRatCount
import EncGrammar

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder

namespace E949.Enc
open E949.External
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {ι α : Type} [LinearOrder α] [OrderBot α]
    (F : CompleteOrderedFieldM M) (wf : WellFounded (L_ZFC.Mem (M := M)))
    {K A : M} {idx : ι → M} {data : Data ι α}

include wf

/-- All spectra of finite supports belong to a single internally small family. -/
theorem spectrum_bound (hk : IsInfCardinalM K) :
    ∃ T : M, CardLeM T K ∧ ∀ E S : M, grammar F K E S → S ∈ₘ T := by
  let D := atlas K (ratSetM F) (rat F 0)
  let add := vectorAdd K (ratSetM F) (rat F 0) (def_ratAdd F)
  have hd : DefFn2 M add := def_vectorAdd _ _ _ _
  let P := sepM (syntaxUniverse D) (least_def (syntaxUniverse D) (syntaxStep_def add hd))
  have hP : CardLeM P K := syntax_bound hk hd (atlas_spaces F wf hk)
    (atlas_bound hk (cardLeM_refl _)) wf
  have cover : CardLeM (imageM P defFn1_sndM) P := by
    have hy : ∀ a : M, a ∈ₘ P → sndM a ∈ₘ imageM P defFn1_sndM :=
      fun a ha => (mem_imageM _).mpr ⟨a,ha,rfl⟩
    apply cardLeM_of_surj (isFuncM_mkFuncM defFn1_sndM hy)
    intro y h
    obtain ⟨a,ha,rfl⟩ := (mem_imageM _).mp h
    exact ⟨a,ha,appM_mkFuncM defFn1_sndM hy ha⟩
  refine ⟨imageM P defFn1_sndM,cardLeM_trans cover hP,?_⟩
  intro E S g
  have h : GeneratedM add hd D (vectors E (ratSetM F) (rat F 0)) S := g
  exact (mem_imageM _).mpr ⟨_,(mem_sepM _).mpr ⟨h.1,h⟩,sndM_opairM _ _⟩

/-- The main forcing has size at most the coordinate cardinal, internally in M. -/
theorem RealizesPieces.card_bound (R : RealizesPieces idx (rat F) data A)
    (hi : Function.Injective idx) (ki : Set.range idx = members K)
    (hk : IsInfCardinalM K) : CardLeM A K := by
  obtain ⟨T,ht,cover⟩ := spectrum_bound F wf hk
  apply cardLeM_trans _ (cardLeM_prod hk (cardLeM_finSubM hk (cardLeM_refl K)) ht)
  apply cardLeM_of_subM
  intro p hp
  obtain ⟨P,hP,valid⟩ := (R.codes p).mp hp
  obtain ⟨E,S,fin,gen,rep⟩ := syntax_code F wf data hi ki hk valid.1 valid.2.1
  rw [rep_piece_eq F hP rep]
  exact opairM_mem_prodM.mpr ⟨fin,cover E S gen⟩

#print axioms RealizesPieces.card_bound
end E949.Enc
