import BadName
import CHSelect
import EncDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.Enc
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable (P : ForcingPoset M) {G : Set M} (hG : IsGenericFilter P G)
local notation "N" => ForcingExt P hG
local notation "ι" => embedG P hG

theorem pick {I : N} {A : N → N} (d : DefFn1 N A) (V : M)
    (old : ∀ i, i ∈ₘ I → A i ∈ₘ ι V)
    (τ : PName P) (name : mkExt P hG τ = imageM I d)
    {p : M} (hp : p ∈ G) :
    ∃ f : N → N, DefFn1 N f ∧ ∀ i, i ∈ₘ I →
      ∃ q ∈ G, ∃ x : M, ple P q p ∧ chosen P τ q x ∧ A i = ι x ∧ f i = ι q := by
  have hd := (Def1.comp_fn defFn1_fstM (Def1.of_def2_right p (def2_ple P))).and
    (comp₂ (defChosen P τ) defFn1_fstM defFn1_sndM)
  let T := sepM (P.P ×ₘ V) hd
  have dd : Def2 N (fun i q => opairM q (A i) ∈ₘ ι T) := by
    apply curry₂
    have he : Def2 N (fun z y => opairM (sndM z) (A (fstM z)) = y) := by
      apply curry₂
      exact comp₃ defFn2_opairM (defFn1_fstM.comp defFn1_sndM)
        ((defFn1_fstM.comp defFn1_fstM).comp d) defFn1_sndM
    have h := Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (ι T))).and he)

    exact h.iff_of_equiv fun x => by simp
  obtain ⟨f,df,hf⟩ := CH.select_internal I (mkExt P hG ⟨Gdot P,isPName_Gdot P⟩) dd (by
    intro i hi
    obtain ⟨x,hx,e⟩ := (mem_embedG_iff P hG _ _).mp (old i hi)
    have hm : ι x ∈ₘ mkExt P hG τ := by
      rw [name,← e]
      exact (mem_imageM d).mpr ⟨i,hi,rfl⟩
    obtain ⟨q,hq,hc⟩ := (mkExt_mem_iff P hG ⟨checkM P x,isPName_checkM P x⟩ τ).mp hm
    obtain ⟨r,hr,rp,rq⟩ := hG.compat hp hq
    refine ⟨ι r,(mem_Gdot_iff P hG _).mpr ⟨r,hr,rfl⟩,?_⟩
    rw [e,← embedG_opairM]
    apply (embedG_mem_iff P hG).mpr
    apply (mem_sepM hd).mpr
    rw [fstM_opairM,sndM_opairM]
    exact ⟨opairM_mem_prodM.mpr ⟨hG.sub_P _ hr,hx⟩,rp,forcesMem_le P rq hc⟩)
  refine ⟨f,df,?_⟩
  intro i hi
  obtain ⟨hg,ht⟩ := hf i hi
  obtain ⟨q,hq,eq⟩ := (mem_Gdot_iff P hG _).mp hg
  obtain ⟨x,_,ex⟩ := (mem_embedG_iff P hG _ _).mp (old i hi)
  rw [ex,eq,← embedG_opairM] at ht
  have h := ((mem_sepM hd).mp ((embedG_mem_iff P hG).mp ht)).2
  rw [fstM_opairM,sndM_opairM] at h
  exact ⟨q,hq,x,h.1,h.2,ex,eq⟩

#print axioms pick
end E949.Prep

