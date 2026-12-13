import PrepReflected

open FirstOrder FirstOrder.Language Erdos1127 E949.Enc
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Lists
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable (P Q : ForcingPoset M)
variable {G : Set M} (hG : IsGenericFilter (prodPoset P Q) G)

theorem master_lists (master : Master P Q) (κ : M) : HasLists P Q hG κ := by
  let T := prodPoset P Q
  intro f hf
  obtain ⟨τ,rfl⟩ := Quotient.exists_rep f
  change IsFuncM (mkExt T hG τ) _ _ at hf
  let R := fun n p => ∃ y, y ∈ₘ κ ∧ chosen T τ p (opairM n y)
  have x := defFn1_fstM (M := M)
  have y := defFn1_sndM (M := M)
  have dr : Def2 M R := by
    apply curry₂
    apply ex_def
    exact (Def1.comp_fn y (Def1.mem_const κ)).and
      (comp₂ (defChosen T τ) (x.comp y) ((x.comp x).comp2 y defFn2_opairM))
  obtain ⟨D,sub,small,lift',meet⟩ := reflected P Q hG master dr (by
    rintro n p q hle ⟨v,hv,h⟩
    exact ⟨v,hv,forcesMem_le T hle h⟩)
  have dz := comp₂ dr x y
  let Z := sepM (omegaM M ×ₘ D) dz
  have spec : ∀ z, z ∈ₘ Z ↔ z ∈ₘ (omegaM M ×ₘ D) ∧ R (fstM z) (sndM z) :=
    fun _ => mem_sepM dz
  have dv : Def2 M (fun z v => chosen T τ (sndM z) (opairM (fstM z) v)) :=
    curry₂ (comp₂ (defChosen T τ) (x.comp y) ((x.comp x).comp2 y defFn2_opairM))
  obtain ⟨val,dval,good⟩ := CH.select_internal Z κ dv (fun z hz => ((spec z).mp hz).2)
  let write := fun z => opairM (opairM (fstM z) (val z)) (fstM (sndM z))
  have dw : DefFn1 M write := (x.comp2 dval defFn2_opairM).comp2 (y.comp x) defFn2_opairM
  have hw : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩
  have cnt : CardLeM Z (omegaM M) := cardLeM_trans (cardLeM_of_subM (sepM_sub dz))
    (cardLeM_prod hw (cardLeM_refl _) small)
  refine ⟨imageM Z dw,?_,CHStage.image_bound dw cnt,?_⟩
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := (mem_imageM dw).mp ht
    obtain ⟨n,hn,s,hs,rfl⟩ := mem_prodM.mp ((spec z).mp hz).1
    have hv := (good _ hz).1
    obtain ⟨a,ha,b,_,rfl⟩ := mem_prodM.mp (sub _ hs)
    simp only [write,fstM_opairM,sndM_opairM]
    exact opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hn,hv⟩,ha⟩
  intro n v hn hv
  rw [← embedG_opairM]
  constructor
  · intro h
    obtain ⟨p,hp,hc⟩ := (mkExt_mem_iff T hG
      ⟨checkM T (opairM n v),isPName_checkM T _⟩ τ).mp h
    obtain ⟨s,hsg,hs,hr⟩ := meet n hn ⟨p,hp,v,hv,hc⟩
    have hz : opairM n s ∈ₘ Z := (spec _).mpr ⟨opairM_mem_prodM.mpr ⟨hn,hs⟩,by
      rw [fstM_opairM,sndM_opairM]; exact hr⟩
    have ch := (good _ hz).2
    rw [fstM_opairM,sndM_opairM] at ch
    have h' : embedG T hG (opairM n (val (opairM n s))) ∈ₘ mkExt T hG τ := ⟨s,hsg,ch⟩
    rw [embedG_opairM] at h h'
    have eq : val (opairM n s) = v := (embedG_inj T hG).mp
      ((appM_eq_of_mem hf h').symm.trans (appM_eq_of_mem hf h))
    refine ⟨fstM s,?_,(mem_imageM dw).mpr ⟨_,hz,?_⟩⟩
    · obtain ⟨a,_,b,_,rfl⟩ := mem_prodM.mp (sub _ hs)
      rw [fstM_opairM]
      exact ⟨b,hsg⟩
    · simp only [write,fstM_opairM,sndM_opairM,eq]
  · rintro ⟨p,hp,hk⟩
    obtain ⟨z,hz,eq⟩ := (mem_imageM dw).mp hk
    have ch := (good _ hz).2
    obtain ⟨m,_,s,hs,rfl⟩ := mem_prodM.mp ((spec z).mp hz).1
    simp only [write,fstM_opairM,sndM_opairM] at ch eq
    obtain ⟨eq',he⟩ := opairM_inj eq
    rw [← he] at hp
    rw [← eq']
    exact ⟨s,lift' s hs hp,ch⟩

theorem master_power (master : Master P Q) {κ : M} (hκ : IsInfCardinalM κ)
    (hp : CardLeM P.P κ) (power : CardLeM (funsM (omegaM M) κ) κ) :
    CardLeM (funsM (omegaM (ForcingExt (prodPoset P Q) hG)) (embedG (prodPoset P Q) hG κ))
      (embedG (prodPoset P Q) hG κ) :=
  lists_bound P Q hG (master_lists P Q hG master κ) hκ hp power

#print axioms master_power
end E949.Prep.Lists
