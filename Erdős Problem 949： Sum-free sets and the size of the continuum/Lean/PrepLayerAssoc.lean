import PrepLayerSplit
open FirstOrder FirstOrder.Language Erdos1127
open scoped FirstOrder
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
namespace E949.Layer
variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

noncomputable def mul_iso (P : ForcingPoset M) {Q R S : ForcingPoset M}
    (e : ForcingPosetIso Q (prodPoset R S)) :
    ForcingPosetIso (prodPoset P Q) (prodPoset (prodPoset P R) S) := by
  let f : M → M := fun x =>
    opairM (opairM (fstM x) (fstM (e.e ⬝ₘ sndM x))) (sndM (e.e ⬝ₘ sndM x))
  have d := DefFn1.comp defFn1_sndM (DefFn2.fix_left defFn2_appM e.e)
  have df : DefFn1 M f :=
    DefFn1.comp2 (DefFn1.comp2 defFn1_fstM (DefFn1.comp d defFn1_fstM) defFn2_opairM)
      (DefFn1.comp d defFn1_sndM) defFn2_opairM
  have val : ∀ x, x ∈ₘ (prodPoset P Q).P → f x ∈ₘ (prodPoset (prodPoset P R) S).P := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp hx
    obtain ⟨r,hr,s,hs,h⟩ := mem_prodM.mp (e.map_mem hb)
    simp only [f,fstM_opairM,sndM_opairM,h]
    exact opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨ha,hr⟩,hs⟩
  refine ⟨mkFuncM (prodPoset P Q).P df,⟨⟨isFuncM_mkFuncM df val,?_⟩,?_⟩,?_,?_⟩
  · intro x hx y hy he
    rw [appM_mkFuncM df val hx,appM_mkFuncM df val hy] at he
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := mem_prodM.mp hy
    obtain ⟨r,_,s,_,h⟩ := mem_prodM.mp (e.map_mem hb)
    obtain ⟨u,_,v,_,k⟩ := mem_prodM.mp (e.map_mem hd)
    simp only [f,fstM_opairM,sndM_opairM,h,k] at he
    obtain ⟨hh,rfl⟩ := opairM_inj he
    obtain ⟨rfl,rfl⟩ := opairM_inj hh
    rw [e.isBij.1.2 b hb d hd (h.trans k.symm)]
  · intro x hx
    obtain ⟨a,ha,s,hs,rfl⟩ := mem_prodM.mp hx
    obtain ⟨p,hp,r,hr,rfl⟩ := mem_prodM.mp ha
    obtain ⟨q,hq,h⟩ := e.isBij.2 (opairM r s) (opairM_mem_prodM.mpr ⟨hr,hs⟩)
    have hm : opairM p q ∈ₘ (prodPoset P Q).P := opairM_mem_prodM.mpr ⟨hp,hq⟩
    exact ⟨_,hm,by rw [appM_mkFuncM df val hm]; simp only [f,fstM_opairM,sndM_opairM,h]⟩
  · intro x y hx hy
    rw [appM_mkFuncM df val hx,appM_mkFuncM df val hy]
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := mem_prodM.mp hy
    obtain ⟨r,_,s,_,h⟩ := mem_prodM.mp (e.map_mem hb)
    obtain ⟨u,_,v,_,k⟩ := mem_prodM.mp (e.map_mem hd)
    rw [ple_prodPoset_iff,e.map_le b d hb hd]
    simp only [f,fstM_opairM,sndM_opairM,h,k,ple_prodPoset_iff,and_assoc]
  · rw [appM_mkFuncM df val (prodPoset P Q).one_mem]
    change f (opairM P.one Q.one) = opairM (opairM P.one R.one) S.one
    have h : (e.e ⬝ₘ Q.one) = opairM R.one S.one := e.map_one
    simp only [f,fstM_opairM,sndM_opairM,h]

#print axioms mul_iso
end E949.Layer
